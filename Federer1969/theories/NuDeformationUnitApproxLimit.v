(** Federer (1969), 4.2.26, pp. 426 and 431. The geometric
    ordinary approximants, also after the integral
    correction, converge to the original class. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentMassSealed
  RectifiableCurrentApproximationUP FlatChainsModNuSize
  FlatChainsModNuMass FlatChainsModNuMassApprox FlatChainsModNuCongruence
  NuDeformationApproximationSupportSequence NuDeformationLimitFlat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitApproxLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables K L : smooth_compact_set hNX U.
Hypothesis hKL : smooth_compact_carrier K `<=` smooth_compact_carrier L.
Variables nu p : nat.
Local Notation C := (@current_space R h2 n U hU p).
Local Notation M := (@CurrentMass.value R h2 n p U hU).
Local Notation Fnu J := (@nu_flat_size R h2 n U hU J nu p).
Local Notation q := (@nu_deformation_approximation_error R).
Local Notation Lim := (@nu_deformation_flat_limit R h2 n U hU nu L p).
Variable T : C.
Variables Y Corr : nat -> C.
Hypothesis hY : forall i, (Fnu K (Y i - T) <= (q i)%:E)%E.
Variable phi : nat -> nat.
Hypothesis hPhi : forall i, (i <= phi i)%N.

(** Source for [nu_deformation_unit_corrected_limit]:
    the ordinary small mass of the correction incurs at
    most that mass in the modular flat size, so correction
    does not change the limit of Federer 4.2.26, p. 426,
    in the construction on p. 431. *)
Lemma nu_deformation_unit_corrected_limit (c : R) :
  0 <= c ->
  (forall i, @is_rectifiable_current_supported_in R h2 n p U hU K (Corr i)) ->
  (forall i, (M (Corr i) <= (c * q i)%:E)%E) ->
  Lim T (fun i => Y (phi i) - Corr (phi i)).
Proof.
move=> hc hCorr hCost e he.
have hc1 : 0 < 1 + c by rewrite ltr_wpDr ?ltr01.
have heta : 0 < e / (1 + c) by rewrite divr_gt0.
have [N hN] := @nu_deformation_approximation_error_small R _ heta.
exists N=> i hi /=.
pose k := phi i.
have eD : T - (Y k - Corr k) = (T - Y k) + Corr k
  by rewrite opprB [Corr k - Y k]addrC addrA.
rewrite eD.
apply: le_lt_trans (@nu_flat_size_mono R h2 n U hU nu K L p _ hKL) _.
apply: le_lt_trans (@nu_flat_size_add_any R h2 n U hU nu K p _ _) _.
have hT : (Fnu K (T - Y k) <= (q k)%:E)%E.
  by rewrite -opprB nu_flat_size_opp; exact: hY.
have hF := @nu_flat_size_le_rect_mass R h2 n U hU nu K p
  (Corr k) (hCorr k).
apply: le_lt_trans (leeD hT (le_trans hF (hCost k))) _.
have eAdd : q k + c * q k = (1 + c) * q k by rewrite mulrDl mul1r.
rewrite -EFinD lte_fin eAdd.
have hk := hN k (leq_trans hi (hPhi i)).
have hx : (1 + c) * q k < (1 + c) * (e / (1 + c)).
  by rewrite (ltr_pM2l hc1).
have eCancel : (1 + c) * (e / (1 + c)) = e.
  by rewrite mulrC divfK ?gt_eqF.
by rewrite eCancel in hx.
Qed.

(** Source for [nu_deformation_unit_approximant_limit]:
    the subsequence of the original approximation on p. 426
    converges in every larger compact used on p. 431. *)
Lemma nu_deformation_unit_approximant_limit :
  Lim T (fun i => Y (phi i)).
Proof.
move=> e he.
have [N hN] := @nu_deformation_approximation_error_small R e he.
exists N=> i hi.
apply: le_lt_trans (@nu_flat_size_mono R h2 n U hU nu K L p _ hKL) _.
rewrite -opprB nu_flat_size_opp.
apply: le_lt_trans (hY (phi i)) _.
by rewrite lte_fin; exact: hN (phi i) (leq_trans hi (hPhi i)).
Qed.
End NuDeformationUnitApproxLimit.
