(** Federer (1969), 5.2.5, p. 540. The factorial
    growth inequality in the Hilbert norm of the
    higher differentials implies analyticity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import Hom RealNormUP InnerProductUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations LinearBasis
  ContinuousMultilinearSealed NormHigherDifferentialUP
  NormHigherDifferentialSymmetricForm NormRegularity NormAnalyticUP NormAnalyticTaylor
  SymmetricForms SymmetricFormInner SymmetricFormHilbertBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HilbertGrowthAnalytic.
Variable R : realType.
Variables X Y : lmodType R.
Variables (B : X -> X -> R) (C : Y -> Y -> R).
Hypotheses (hB : is_inner_product B) (hC : is_inner_product C).
Local Notation NX := (inner_norm hB).
Local Notation NY := (inner_norm hC).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation hNY := (inner_norm_real_norm hC).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY hNX hNY).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY hNX hNY).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY hNX hNY).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X Y NX NY hNX hNY).
Variable m : nat.
Variable e : 'I_m -> X.
Hypothesis he : is_basis e.
Variables (U : set X) (f : X -> Y).

(** Source for [harmonic_hilbert_growth_analytic]: the final step
    of Federer 5.2.5, p. 540. The diagonal estimate of 1.10.6,
    p. 49, gives the criterion of 3.1.24, pp. 237–238, from
    the exact Hilbert norm of the derivative. *)
Theorem harmonic_hilbert_growth_analytic (A H : R) a :
  U a -> 0 <= A -> 0 <= H -> norm_class_all_orders hNX hNY U f ->
  (forall n x (z : Z n) (phi : S_m X Y n), (0<n)%N -> U x ->
    has_norm_higher_differential NX ev ZN U f n x z ->
    (forall t, phi t = ev n [ffun j => tnth t j] z) ->
    Num.sqrt ((n`!)%:R : R) * symmetric_form_norm hB hC he n phi <=
      A*H^+n*(n`!)%:R) ->
  @norm_taylor_analytic_at R X Y NX NY hNX hNY U f a.
Proof.
move=> ha hA hH hf hBound.
apply: norm_diagonal_analytic_taylor.
exists U, ((A+1)*H); split=> //; split; first by move=> x hx.
split=> // n hn x hx z hz v hv.
have [phi [hPhi _]] := @norm_higher_differential_symmetric_form_exists R n X Y
  NX NY hNX hNY Z ev ZN hZ U f x z hz.
have hFact : (0 < (n`!)%:R :> R) by rewrite ltr0n fact_gt0.
have hInv : 0 <= ((n`!)%:R : R)^-1 by rewrite invr_ge0 ltW.
have hDiag := symmetric_form_diagonal_norm_bound hB hC he phi v.
have hTuple : [ffun j => tnth [tuple v | i<n] j] = [ffun _ => v].
  by apply/ffunP=> j; rewrite !ffunE tnth_mktuple.
rewrite hPhi hTuple in hDiag.
have hPowV : (NX v)^+n <= 1.
  have hOne := lerXn2r n (inner_norm_nonnegative hB v) ler01 hv.
  by rewrite expr1n in hOne.
have hD : NY (ev n [ffun _ => v] z) <= A*H^+n*(n`!)%:R.
  apply: le_trans hDiag _.
  have hn0 := inner_norm_nonnegative (symmetric_form_inner_productP hB hC he n) phi.
  have hs0 : 0 <= Num.sqrt ((n`!)%:R : R) := sqrtr_ge0 _.
  have hP := ler_wpM2r hn0 (ler_wpM2l hs0 hPowV).
  rewrite mulr1 in hP.
  exact: (le_trans hP (hBound n x z phi hn hx hz hPhi)).
rewrite inner_normZ (ger0_norm hInv).
have hScaled := ler_wpM2l hInv hD.
have hCancel : ((n`!)%:R : R)^-1*(A*H^+n*(n`!)%:R) = A*H^+n.
  by rewrite [A*H^+n*(n`!)%:R]mulrC mulrA mulVf ?gt_eqF ?mul1r.
rewrite hCancel in hScaled.
apply: le_trans hScaled _.
change (A*H^+n <= ((A+1)*H)^+n).
rewrite exprMn.
have hAP : 1 <= A+1 by rewrite lerDr.
have hAP0 := le_trans ler01 hAP.
have hPow : 1 <= (A+1)^+n.-1.
  have hOne := lerXn2r n.-1 ler01 hAP0 hAP.
  by rewrite expr1n in hOne.
have hW := ler_wpM2l hAP0 hPow.
have hS : (n.-1.+1 = n)%N := prednK hn.
rewrite mulr1 -exprS hS in hW.
have hAdd : A <= A+1 by rewrite lerDl.
have hPowA : A <= (A+1)^+n := le_trans hAdd hW.
exact: (ler_wpM2r (exprn_ge0 n hH) hPowA).
Qed.
End HilbertGrowthAnalytic.
