function Get-ResidualPair {
    param([string]$content)

    # 1. YAML frontmatter (corrected regex)
    if ($content -match '(?ims)^---\s*(.*?)\s*^---\s*') {
        $fm = $matches[1]
        $c = $null; $i = $null
        if ($fm -match '(?i)claimed:\s*([0-9.]+)') { $c = [double]$matches[1] }
        if ($fm -match '(?i)interior:\s*([0-9.]+)') { $i = [double]$matches[1] }
        if ($c -ne $null -and $i -ne $null) {
            return @{ Claimed = $c; Interior = $i; Source = "YAML" }
        }
    }

    # 2. Inline residual
    if ($content -match '(?i)residual\s*=\s*([0-9.]+)\s*[-\u2212]\s*([0-9.]+)') {
        return @{ Claimed = [double]$matches[1]; Interior = [double]$matches[2]; Source = "Inline" }
    }

    # 3. Flexible key-value
    $c = $null; $i = $null
    if ($content -match '(?i)(?:claimed|claim)\s*[=:]\s*([0-9.]+)') { $c = [double]$matches[1] }
    if ($content -match '(?i)(?:interior|int)\s*[=:]\s*([0-9.]+)') { $i = [double]$matches[1] }
    if ($c -ne $null -and $i -ne $null) {
        return @{ Claimed = $c; Interior = $i; Source = "Flexible" }
    }

    return $null
}
