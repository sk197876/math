(** Federer (1969), 4.2.26, pp. 424, 430 and 432. A
    Lipschitz pushforward preserves congruence, and its
    normal mass is controlled by one power of a bound
    at least one, in the approximation argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet LipschitzUP CurrentSpaces
  CurrentBoundary CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzPushforwardBoundary
  FlatCurrentsUP IntegralCurrentClassesUP FlatChainsModNuCongruence
  FlatChainsModNuSize FlatChainsModNuNormalMass FlatChainsModNuMass
  FlatChainsModNuPushforward NuMassPushBound NuStraighteningSupport
  NuBoundaryChartPush.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuApproximationPush.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation bd j := (@current_boundary R h2 n j Full hFull).
Local Notation IF m := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Flat m := (@is_flat_current R h2 n m Full hFull).
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation sup m := (@nu_support R h2 n Full hFull nu m).
Local Notation Mnu m := (@nu_mass R h2 n Full hFull nu m).
Local Notation Nnu m := (@nu_normal_mass R h2 n Full hFull nu m).
Variable f : X -> X.
Hypothesis hf : @is_locally_metric_lipschitz R XT XT Full f.
Local Notation im := (fun (_ : X) (_ : True) => I).
Local Notation Push m T hT := (@CurrentFlatLipschitzPushforward.value
  R h2 n n m Full Full hFull hFull f im hf T hT).
Variable L : R.
Hypothesis hL : @is_metric_lipschitz_bound R XT XT Full f L.

(** Source for [nu_approximation_push_carrier]: the pushforward
    of a modular class has modular support in the image of the
    ordinary support of any chosen integral-flat lift, pp. 425, 432. *)
Lemma nu_approximation_push_carrier m (T S : C m) (hT : Flat m T)
    (hS : Flat m S) : IF m T -> IF m S -> Cong m T S ->
  sup m (Push m T hT) `<=` f @` spt m S.
Proof.
move=> hTI hSI hEq.
have hEqP := @nu_boundary_chart_push_congruent R h2 n n nu f hf m
  T S hT hS hTI hSI hEq.
rewrite (nu_straightening_support_congruent hEqP).
move=> x hx.
apply: (@current_flat_lipschitz_pushforward_support R h2 n n m Full Full
  hFull hFull f im hf S hS x).
exact: (@federer_4_2_26_support_subset R h2 n Full hFull nu m _
  (@nu_boundary_chart_push_integral_flat R h2 n n f hf m S hS hSI) x hx).
Qed.

(** Source for [nu_approximation_push_normal_mass]: the
    estimate for the normal mass in the final line of
    4.2.20, p. 417, with modular masses as on p. 432. *)
Lemma nu_approximation_push_normal_mass m (T : C m) (hT : Flat m T) :
  1 <= L -> IF m T -> (Nnu m (Push m T hT) <= (L ^+ m)%:E * Nnu m T)%E.
Proof.
move=> hOne hIF.
case: m T hT hIF => [|j] T hT hIF.
  exact: (@federer_4_2_26_mass_pushforward_bound R h2 n n Full Full hFull
    hFull f im hf nu 0%N T hT L hIF hL).
have hIB := nu_global_boundary_integral_flat hIF.
have hBF : Flat j (bd j T) by have [K hK] := hIB; exact: nu_flat_if_flat hK.
have eB := @current_flat_lipschitz_pushforward_boundary R h2 n n j Full Full
  hFull hFull f im hf T hT hBF.
have hTop := @federer_4_2_26_mass_pushforward_bound R h2 n n Full Full hFull
  hFull f im hf nu j.+1 T hT L hIF hL.
have hLower := @federer_4_2_26_mass_pushforward_bound R h2 n n Full Full hFull
  hFull f im hf nu j (bd j T) hBF L hIB hL.
change (is_true ((Mnu j.+1 (Push j.+1 T hT) + Mnu j (bd j (Push j.+1 T hT)))
  <= (L ^+ j.+1)%:E * (Mnu j.+1 T + Mnu j (bd j T)))%E).
rewrite eB (ge0_muleDr _ (nu_mass_ge0 _ _) (nu_mass_ge0 _ _)).
apply: leeD hTop (le_trans hLower _).
have hExp : ((L ^+ j)%:E <= (L ^+ j.+1)%:E)%E.
  rewrite lee_fin exprS -{1}[L ^+ j]mul1r.
  exact: (ler_wpM2r (exprn_ge0 _ hL.1) hOne).
exact: (lee_wpmul2r (@nu_mass_ge0 R h2 n Full hFull nu j (bd j T)) hExp).
Qed.
End NuApproximationPush.
