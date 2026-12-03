param([string]$FormalRoot = 'E:/Articles/Nonlinear dynamic mechanisms in a RDC/formal')
$ErrorActionPreference = 'Stop'
$lean = Join-Path $FormalRoot 'tooling/lean-4.19.0-windows/bin/lean.exe'
$packages = Join-Path $FormalRoot '.lake/packages'
$libraries = Get-ChildItem -LiteralPath $packages -Directory | ForEach-Object {
    Join-Path $_.FullName '.lake/build/lib/lean'
} | Where-Object { Test-Path -LiteralPath $_ }
$mathlib = Join-Path $packages 'mathlib'
$revision = & git -c "safe.directory=$mathlib" -C $mathlib rev-parse HEAD
if ($LASTEXITCODE -ne 0) { throw 'Cannot identify mathlib' }
$version = & $lean --version
$outputs = Join-Path (Split-Path -Parent $PSScriptRoot) 'outputs'
$objects = Join-Path $PSScriptRoot 'TriplePointC-check'
New-Item -ItemType Directory -Force -Path $objects | Out-Null
$env:LEAN_PATH = (@($objects) + $libraries) -join ';'
$env:LEAN_NUM_THREADS = '2'
$modules = @('TriplePointCModel','TriplePointCGeometry','TriplePointCProfile','TriplePointC')
$record = @("Lean: $version", "Mathlib commit: $revision")
Push-Location -LiteralPath $outputs
try {
    foreach ($module in $modules) {
        $source = "$module.lean"
        $before = (Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash
        $diagnostics = @(& $lean -o (Join-Path $objects "$module.olean") $source 2>&1)
        if ($LASTEXITCODE -ne 0 -or $diagnostics.Count -ne 0) {
            $diagnostics
            throw "Compilation produced errors or warnings for $source"
        }
        if ((Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash -ne $before) {
            throw "Source changed while compiling $source"
        }
        $record += "Compiled $source exit 0, SHA256 $before"
    }
} finally { Pop-Location }
$checkFile = Join-Path $PSScriptRoot 'TriplePointCCheck.lean'
$result = @(& $lean $checkFile 2>&1)
if ($LASTEXITCODE -ne 0 -or $result.Count -ne 2) {
    $result
    throw 'Independent import, semantic checks or declaration check failed'
}
if ($result[0] -cne 'TriplePointC.FinalConjecture : Prop') {
    throw "Unexpected declaration type: $($result[0])"
}
if ($result[1] -cnotmatch "^'TriplePointC\.FinalConjecture' depends on axioms: \[([^\]]+)\]$") {
    throw "Unexpected axiom output: $($result[1])"
}
foreach ($dependency in ($Matches[1] -split ', ')) {
    if ($dependency -cnotin @('propext','Classical.choice','Quot.sound')) {
        throw "Unexpected dependency: $dependency"
    }
}
$record += 'Independent import and semantic checks: exit 0'
$record += $result
$record | Set-Content -LiteralPath (Join-Path $outputs 'TriplePointC-audit.txt') -Encoding utf8
$record
