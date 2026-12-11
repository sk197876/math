(** Federer (1969), 4.2.26, pp. 427, 429 and 432. The
    modular normal-mass sublevels are closed for the
    fixed-compact flat metric. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentBoundary
  IntegralCurrentClassesUP FlatChainsModNuSize FlatChainsModNuBoundary
  FlatChainsModNuMass FlatChainsModNuNormalMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuCompactnessNormalMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Variable K : smooth_compact_set hNX Full.
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation Bd j := (@current_boundary R h2 n j Full hFull).
Local Notation IF m :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull m K).
Local Notation Fnu m := (@nu_flat_size R h2 n Full hFull K nu m).
Local Notation Mnu m := (@nu_mass R h2 n Full hFull nu m).
Local Notation Nnu m := (@nu_normal_mass R h2 n Full hFull nu m).

(** Source for [ereal_sum_thresholds]: for the bounded normal
    mass family of Federer 4.2.26, p. 432, finite lower
    thresholds for the two terms in N^nu suffice to apply
    the two lower semicontinuity bounds from p. 427. *)
Local Lemma ereal_sum_thresholds (a b : \bar R) (c : R) :
  (0 <= a)%E -> (0 <= b)%E -> (c%:E < a + b)%E ->
  exists x y : R, (x%:E < a)%E /\ (y%:E < b)%E /\ c < x + y.
Proof.
move=> ha hb hc.
have hMinus : ((-1 : R)%:E < 0)%E by rewrite lte_fin oppr_lt0 ltr01.
have [->|haInf] := eqVneq a +oo%E.
  exists (c + 2), (-1); split; first exact: ltry _.
  split; last by lra.
  exact: lt_le_trans hMinus hb.
have [->|hbInf] := eqVneq b +oo%E.
  exists (-1), (c + 2); split; last by split; [exact: ltry _|lra].
  exact: lt_le_trans hMinus ha.
have hFinA : a \is a fin_num by rewrite ge0_fin_numE // lt_neqAle haInf leey.
have hFinB : b \is a fin_num by rewrite ge0_fin_numE // lt_neqAle hbInf leey.
move: hc; rewrite -(fineK hFinA) -(fineK hFinB) -EFinD lte_fin=> hc.
pose d := (fine a + fine b - c) / 3.
have hd : 0 < d by rewrite /d divr_gt0 ?subr_gt0 ?ltr0n.
exists (fine a - d), (fine b - d); split.
  by rewrite -(fineK hFinA) lte_fin; lra.
split.
  by rewrite -(fineK hFinB) lte_fin; lra.
by rewrite /d; lra.
Qed.

(** Source for [nu_compactness_normal_mass_lower_semicontinuous]:
    p. 427 gives lower semicontinuity of the two masses in
    N^nu, and p. 424 bounds the flat size of the boundary.
    Together they keep the limit in each level on p. 432. *)
Lemma nu_compactness_normal_mass_lower_semicontinuous m (T : C m) (c : R) :
  IF m T -> (c%:E < Nnu m T)%E ->
  exists e : R, 0 < e /\ forall U : C m, IF m U ->
    (Fnu m (U - T) < e%:E)%E -> (c%:E < Nnu m U)%E.
Proof.
case: m T => [|j] T hT /= hC.
  exact: (@federer_4_2_26_mass_lower_semicontinuous
    R h2 n Full hFull nu K 0%N T c%:E hT hC).
have [a [b [ha [hb hAB]]]] := ereal_sum_thresholds
  (nu_mass_ge0 nu T) (nu_mass_ge0 nu (Bd j T)) hC.
have hBT : IF j (Bd j T) := nu_flat_boundary_integral_flat hT.
have [e [he hT0]] := @federer_4_2_26_mass_lower_semicontinuous
  R h2 n Full hFull nu K j.+1 T a%:E hT ha.
have [f [hf hB0]] := @federer_4_2_26_mass_lower_semicontinuous
  R h2 n Full hFull nu K j (Bd j T) b%:E hBT hb.
exists (Num.min e f); split; first by rewrite lt_min he hf.
move=> U hU hBound.
have hNear : (Fnu j.+1 (U - T) < e%:E)%E.
  apply: lt_le_trans hBound _; by rewrite lee_fin ge_min lexx.
have hB : (Fnu j (Bd j U - Bd j T) < f%:E)%E.
  rewrite -raddfB.
  apply: le_lt_trans (@federer_4_2_26_boundary_bound R h2 n Full hFull K
    nu j (U - T)) _.
  apply: lt_le_trans hBound _; by rewrite lee_fin ge_min lexx orbT.
have hAU := hT0 U hU hNear.
have hBU := hB0 (Bd j U) (nu_flat_boundary_integral_flat hU) hB.
apply: lt_le_trans _ (leeD (ltW hAU) (ltW hBU)).
by rewrite -EFinD lte_fin.
Qed.
End NuCompactnessNormalMass.
