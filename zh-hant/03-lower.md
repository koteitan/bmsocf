[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/03-lower.md) | [Chinese (Traditional)](../zh-hant/03-lower.md) | [English](../en/03-lower.md) | [Japanese](../ja/03-lower.md) | [Korean](../ko/03-lower.md)

# 6. 由 BMS 得到的下界 — $`\lvert Z_2\rvert \le \psi_{\mathrm{FR}}(J_\omega)`$

[概述](../README-zh-hant.md) | [有限反映與坍縮函數的定義](01-def.md) | [上界](02-upper.md)

到這裡才用到 BM4 的展開。我們考慮參數為任意自然數、確實改變矩陣的所有展開，無需使用定義大數的啟動函數。序型的比較採用去除全零行的 [GeneratedArray](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/WellFoundedness.lean) 和 `GeneratedStrictDescent`。

將行數不超過 $`h`$ 的矩陣 $`M`$ 的各列從左到右依次作為圖式 $`D_h(M)`$ 的點。[第 1 節](01-def.md#圖式與初始假設)的初始邊集合 $`A_k(D_h(M))`$ 由所有滿足以下條件的數對 $`(i,j)`$ 組成。從第 $`j`$ 列出發，沿第 $`k`$ 行的父關係追溯一次或多次，就能到達第 $`i`$ 列。父關係採用 Koteitan 的《Bashicu 矩陣的數學定義》。行和列均從 0 開始計數，不存在的行的初始邊集合為空。

展開不會增加行數。由 [expansionAccepted](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/StandardCertificate.lean)，每次真正的展開都有如下下降的證明。

```math
D_h(M[n]) \lt_h D_h(M)
```

這裡用到的反映就是[第 1 節](01-def.md)的同時複製。若分別反映壞塊的各列，就無法保證列之間的邊得到保留。

令 $`\rho_h(D) = \sup \{\rho_h(E)+1 \mid E \lt_h D\}`$。將生成矩陣 $`M`$ 在 BM4 中的位置記為 $`\mathrm{pos}(M)`$，則

```math
\mathrm{pos}(M) \le \rho_h(D_h(M)).
```

事實上，每個小於 $`M`$ 的矩陣都可通過有限次真正的展開得到，因此相應圖式的秩嚴格減小。對 $`M`$ 作良基歸納即可。

另一方面，對任何以 $`D`$ 結尾且標註全為空位的合法詞 $`t`$，都有 $`\rho_h(D) \le \psi(t)`$。對每個 $`E \lt_h D`$，可以附上一份證明來延長這個詞。延長後的詞小於 $`t`$，且支集為空，因此坍縮值也嚴格減小。於是可以對 $`D`$ 作良基歸納。特別地，只含 $`D`$ 的單字母詞小於根。將 $`h`$ 層圖式的集合記為 $`\mathcal D_h`$，就有如下估計。

```math
\begin{aligned}
\lvert Z_2\rvert &= \mathrm{otp}(\mathrm{BM4}) \cr
&\le \sup_{h \lt \omega}\ \sup_{D \in \mathcal D_h} \bigl(\rho_h(D)+1\bigr) \cr
&\le \sup_{h \lt \omega} \psi(J_h) \cr
&= \psi(J_\omega).
\end{aligned}
```

結合[第 5 節](02-upper.md)即可得到主定理的等式。中間出現的圖式秩的上確界也是同一個值。單個矩陣的位置與某個特定詞的坍縮值未必相等。

## 主定理與推論

由 `FR.equality`、`FR.roots_eq`、`FR.height_eq` 和 `FR.sup_types`，第 6 節的圖式秩的上確界 $`\delta`$ 也滿足下列等式。

```math
\begin{aligned}
\lvert Z_2\rvert &= \delta = \psi_{\mathrm{FR}}(J_\omega) \cr
&= \sup_{h \lt \omega} \psi_{\mathrm{FR}}(J_h) \cr
&= \sup_{h \lt \omega} \mathrm{otp}(\mathrm{OT}_h).
\end{aligned}
```

此外，`FR.fragment_lt` 說明每個片段的序型都嚴格小於 $`\lvert Z_2\rvert`$。`#print axioms FR.equality` 的輸出僅包含 `propext`、`Classical.choice` 和 `Quot.sound`。

## Lean 形式化

| 檔案 | Lean 驗證的內容 |
| --- | --- |
| [Reflection.lean](../Reflection.lean) | 標準模型中全部圖式的良基性 `step_wf`，任意模型內部的極小元 `internalMinimum`，BM4 的位置估計 `position_le`，證明 $`\mathrm{z2Ordinal} \le \mathrm{height}`$ 的 `lower`，用詞的值控制秩的充分條件 `pathBound` |

---

[概述](../README-zh-hant.md) | [有限反映與坍縮函數的定義](01-def.md) | [上界](02-upper.md)
