# mathoverflow-247132

Lean 4 formalization resolving [MathOverflow question 247132](https://mathoverflow.net/questions/247132) (posed by Clem.): proves that uniform convergence of intrinsic Riemannian distance functions on a closed connected oriented smooth surface does not imply convergence of the induced conformal structures either in Teichmueller space or in moduli space, even under arbitrarily tight uniform area bounds, and establishes the matching sharp quantitative area-continuity theory on the two-torus.

## Authors

- Shubham Milind Phal
- Gemini (Google DeepMind)

## Main results

- **Negative resolution in both Teichmueller space and moduli space** (`not_teichmuller_continuity`, `Mathoverflow247132.lean#L8334`; `not_moduli_continuity`, `Mathoverflow247132.lean#L8340`; `mathoverflow_247132`, `Mathoverflow247132.lean#L8347`): refutes both `TeichmullerContinuity` (`Mathoverflow247132.lean#L124`) and `ModuliContinuity` (`Mathoverflow247132.lean#L137`).
- **Real-analytic periodic sieve on the two-torus** (`torus_analytic_sieve_cusp_escape`, `Mathoverflow247132.lean#L8269`): explicit trigonometric-polynomial metrics `g_m` on `T^2 = R^2 / Z^2` satisfying `0 <= d_{g_m} - d_{g_i} <= 4 / (m + 5)` with `d_M(g_m, h) -> +infinity` and `d_T(g_m, h) -> +infinity` for every smooth Riemannian metric `h` on `T^2`.
- **All-genus cusp escape** (`all_genus_moduli_cusp_escape`, `Mathoverflow247132.lean#L8303`): constructs pairwise non-homeomorphic closed connected oriented smooth surfaces `Sigma_g` for every integer `g >= 1` with `H^1(Sigma_g; Z) = Z^(2g)` and smooth metrics `g_m` satisfying `0 <= d_{g_m} - d_{g_0} <= 4 / (m + 8)` alongside universal moduli and Teichmueller divergence to `+infinity`.
- **Exact flat-torus distances and sharp bounded-area counterexamples** (`torus_teichmullerDist_flat`, `Mathoverflow247132.lean#L8352`; `torus_moduliDist_vertical_ray`, `Mathoverflow247132.lean#L8361`; `torus_bounded_area_disproof`, `Mathoverflow247132.lean#L8374`): proves `d_T(g_{tau_1}, g_{tau_2}) = (1 / 2) d_H(tau_1, tau_2)` and `d_M(g_{i / Lambda}, g_i) = (1 / 2) log Lambda` (`Lambda >= 1`), and constructs smooth metrics `g_m` on `T^2` for every `Lambda > 1` with `0 <= d_{g_m} - d_{g_i} <= 3 / (m + 5)`, `1 <= Area(g_m) <= Lambda`, `Area(g_m) -> Lambda`, `Ext_{g_m}(a, b) -> Lambda a^2 + b^2 / Lambda`, and asymptotic moduli and Teichmueller jump at least `(1 / 2) log Lambda > 0`.
- **Sharp area lower semicontinuity, Teichmueller defect bound, and extremal-length characterization** (`torus_area_lsc_and_teichmuller_bound`, `Mathoverflow247132.lean#L8407`; `torus_extremalLength_limit_necessary`, `Mathoverflow247132.lean#L8436`; `torus_vertical_ray_achievable_iff`, `Mathoverflow247132.lean#L8454`): proves `liminf Area(g_m) >= Area(g_{tau_0})` and `limsup d_T(g_m, g_{tau_0}) <= (1 / 2) log Lambda` under `d_{g_m} -> d_{g_{tau_0}}` uniformly and asymptotic area ratio `Lambda >= 1` (restoring convergence in `T(T^2)` and `M(T^2)` whenever `Area(g_m) -> Area(g_{tau_0})`), and characterizes achievable limiting homological extremal-length spectra along the vertical ray `i / s` (`s >= 1`). Higher-genus (`g >= 2`) area-convergence rigidity and identity-marking convergence under bounded integral curvature remain open directions.
- **Metric and pseudometric foundations and tensor-uniform continuity** (`riemannianDist_metric`, `Mathoverflow247132.lean#L8196`; `teichmullerDist_pseudometric`, `Mathoverflow247132.lean#L8209`; `moduliDist_pseudometric`, `Mathoverflow247132.lean#L8220`; `moduliDist_le_teichmullerDist`, `Mathoverflow247132.lean#L8231`; `teichmuller_continuous_of_metric_uniform`, `Mathoverflow247132.lean#L8241`; `exists_torusGeometry`, `Mathoverflow247132.lean#L8255`).

## Repository layout

- `Mathoverflow247132.lean`: complete self-contained definitions and proofs (zero `sorry`, standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` only).
- `Challenge.lean`, `Solution.lean`, `comparator.json`: standalone problem interface and `lake comparator` configuration for all 17 exported theorems.
- `paper/mathoverflow_247132.tex`, `paper/mathoverflow_247132.pdf`: companion mathematical exposition with line-anchored Lean index.
- `formalization.yaml`: Palomar `v0.4` metadata and declaration alignment.
- `docbuild/`: `doc-gen4` API documentation package.

## Verification

Toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (declared in `lean-toolchain` and `lakefile.toml`).

```sh
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Licensed under Apache-2.0; see `LICENSE`.

## Registry

Prepared for submission at <https://submit.palomar-registry.org/>.
