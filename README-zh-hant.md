[← Back](https://github.com/koteitan/bmsocf) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 用 BMS 的有限反映定義 $`\lvert Z_2\rvert`$ 的序數坍縮函數

我們在 Lean 中證明了以下等式。FR 表示有限反映（finite reflection）。

```math
\lvert Z_2\rvert
= \psi_{\mathrm{FR}}(J_\omega)
= \sup_{h \lt \omega} \psi_{\mathrm{FR}}(J_h).
```

$`J_h`$ 是對 $`h`$ 層有限圖式作反映所生成的樹的根。構造這棵樹時無需使用 Bashicu Matrix System（BMS）的矩陣或展開規則。允許在樹的每個節點任意標註可數序數，便得到一個很大的良序。坍縮函數利用這些標註，為每個參數指定一個可數序數。

## 章節

1. [有限反映與坍縮函數的定義](zh-hant/01-def.md) — 有限反映、詞的順序與有限項記法
2. [上界](zh-hant/02-upper.md) — 項的編碼與二階算術中最小元原理的證明
3. [下界](zh-hant/03-lower.md) — 用有限圖式的秩估計 BM4 中的位置

**主定理**　[Upper.lean](Upper.lean) 中的 `FR.upper` 給出上界，[FiniteReflection.lean](FiniteReflection.lean) 中的 `FR.lower` 給出下界。兩者合起來得到第一個等式 `FR.equality`，第二個等式由 `FR.limit` 給出。

這裡的 $`\lvert Z_2\rvert`$ 採用 [Z2BM4.Presentation 和 z2Ordinal](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean) 的定義。考慮自然數上的遞迴線性序，其比較關係由算術公式給出，且最小元原理在二階算術中有希爾伯特式證明。取所有這類線性序的序型的上確界。下界證明用到同一專案的 [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean)。

## 重新驗證

將 [apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) 連結指向的版本放在與本儲存庫同級的 `z2_eq_bm4` 目錄，先建置該專案。驗證時使用該專案的 Lean 4.33.0-rc1 和 Mathlib。在本儲存庫的根目錄執行以下指令。

```sh
leanman build -C .
```
