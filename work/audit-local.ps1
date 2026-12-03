$ErrorActionPreference = 'Stop'
$formal = 'E:/Articles/Nonlinear dynamic mechanisms in a RDC/formal'
$lean = Join-Path $formal 'tooling/lean-4.19.0-windows/bin/lean.exe'
$libraries = Get-ChildItem -Directory "$formal/.lake/packages" | ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } | Where-Object { Test-Path -LiteralPath $_ }
$env:LEAN_NUM_THREADS = '2'
$root = Split-Path -Parent $PSScriptRoot
$outputs = Join-Path $root 'outputs'
$source = Join-Path $outputs 'TriplePoint.lean'
$obj = Join-Path $PSScriptRoot 'TriplePoint.olean'
$audit = Join-Path $PSScriptRoot 'TriplePointAudit.lean'
$version = & $lean --version
$mathlibRevision = & git -c "safe.directory=$formal/.lake/packages/mathlib" -C "$formal/.lake/packages/mathlib" rev-parse HEAD
if ($LASTEXITCODE -ne 0) { throw 'Cannot identify mathlib' }
$digest = (Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash
$checks = @(Get-Content -LiteralPath $source -Encoding utf8 | Where-Object { $_ -match '^#print axioms ' } | ForEach-Object { $_ -replace '^#print axioms ', '#print axioms TriplePoint.' })
@('import TriplePoint') + $checks | Set-Content -LiteralPath $audit -Encoding ascii
$env:LEAN_PATH = $libraries -join ';'
$mathlibRoot = Join-Path $formal '.lake/packages/mathlib'
$prodModule = 'Mathlib/MeasureTheory/Integral/Prod'
if (-not (Test-Path (Join-Path $mathlibRoot ".lake/build/lib/lean/$prodModule.olean"))) {
    $prodObject = Join-Path $PSScriptRoot "$prodModule.olean"
    New-Item -ItemType Directory -Force -Path (Split-Path -Parent $prodObject) | Out-Null
    # Lean 4.19 searches a single root per top-level namespace. Expose the
    # checked library alongside the Fubini object while leaving it read-only.
    $mathlibLib = Join-Path $mathlibRoot '.lake/build/lib/lean'
    foreach ($branch in @('Mathlib', 'Mathlib/MeasureTheory', 'Mathlib/MeasureTheory/Integral')) {
        $destination = Join-Path $PSScriptRoot $branch
        foreach ($entry in (Get-ChildItem -LiteralPath (Join-Path $mathlibLib $branch))) {
            $local = Join-Path $destination $entry.Name
            if ($entry.PSIsContainer) {
                if (-not (Test-Path -LiteralPath $local)) {
                    New-Item -ItemType Junction -Path $local -Target $entry.FullName | Out-Null
                }
            } elseif ($entry.Extension -eq '.olean') {
                $copy = Get-Item -LiteralPath $local -ErrorAction SilentlyContinue
                if (-not $copy -or $copy.Length -ne $entry.Length -or $copy.LastWriteTimeUtc -ne $entry.LastWriteTimeUtc) {
                    Copy-Item -LiteralPath $entry.FullName -Destination $local
                }
            }
        }
    }
    Push-Location -LiteralPath $mathlibRoot
    try {
        & $lean -o $prodObject "$prodModule.lean"
        if ($LASTEXITCODE -ne 0) { throw 'Cannot build the mathlib Fubini theorem' }
    } finally { Pop-Location }
}
$env:LEAN_PATH = (@($PSScriptRoot) + $libraries) -join ';'
Push-Location -LiteralPath $outputs
try {
    $build = @(& $lean -o $obj 'TriplePoint.lean' 2>&1)
    if ($LASTEXITCODE -ne 0) { $build; throw 'Lean compilation failed' }
} finally {
    Pop-Location
}
$env:LEAN_PATH = (@($PSScriptRoot) + $libraries) -join ';'
Push-Location -LiteralPath $PSScriptRoot
try {
    $imported = @(& $lean 'TriplePointAudit.lean' 2>&1)
    if ($LASTEXITCODE -ne 0) { $imported; throw 'Independent import failed' }
} finally {
    Pop-Location
}
if ($checks.Count -eq 0 -or $build.Count -ne $checks.Count -or $imported.Count -ne $checks.Count) {
    ($build + $imported) | Where-Object { $_ -notmatch 'depends on axioms:' }
    throw 'Unexpected audit count or extra Lean diagnostics'
}
for ($i = 0; $i -lt $checks.Count; $i++) {
    $name = $checks[$i] -replace '^#print axioms ', ''
    $line = [string]$imported[$i]
    if ($line -ceq "'$name' does not depend on any axioms") { continue }
    $pattern = "^'" + [regex]::Escape($name) + "' depends on axioms: \[([^\]]+)\]$"
    if ($line -cnotmatch $pattern) { throw "Unexpected declaration or diagnostic: $line" }
    foreach ($axiom in ($Matches[1] -split ', ')) {
        if ($axiom -cnotin @('propext', 'Classical.choice', 'Quot.sound')) { throw "Unexpected dependency: $line" }
    }
}
$record = @("Lean module: TriplePoint", "$version", "Mathlib commit: $mathlibRevision", "Source SHA256: $digest", 'Compiled TriplePoint.lean to TriplePoint.olean: exit 0', 'Imported the compiled module in a fresh Lean process: exit 0', "Audited declarations: $($checks.Count)", '') + $imported
$record | Set-Content -LiteralPath (Join-Path $outputs 'TriplePoint-audit.txt') -Encoding utf8
$record
