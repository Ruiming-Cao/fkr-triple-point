param([string]$Source = 'outputs/TriplePoint.lean')
$formal = 'E:/Articles/Nonlinear dynamic mechanisms in a RDC/formal'
$libraries = Get-ChildItem -Directory "$formal/.lake/packages" | ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } | Where-Object { Test-Path -LiteralPath $_ }
$env:LEAN_PATH = (@($PSScriptRoot) + $libraries) -join ';'
$env:LEAN_NUM_THREADS = '2'
& "$formal/tooling/lean-4.19.0-windows/bin/lean.exe" $Source
exit $LASTEXITCODE
