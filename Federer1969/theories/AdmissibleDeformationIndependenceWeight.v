(** Federer (1969), 4.2.2, p. 398: the reduction of the last assertion
    of 4.2.2 to the case of comparable weights.  If u and v are
    admissible weights, so is inf{u, v}.  A u admissible function is
    w admissible for every admissible weight w <= u.  A current that is
    both u and v admissible is inf{u, v} admissible.  These lemmas serve
    both f_{#u}T and the deformation chain H_u(f,g)T. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP NormOpenDomainLaws
  EuclideanLebesgueDimensions
  CurrentDomain CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalCurrentsUP
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentCompactMajorantApproximationUP CurrentAEMajorantRestriction
  CurrentApproximationOpenRestriction ExtendedRealPartial PartialFunctionUP
  PartialExtendedArithmetic PartialExtendedOrderLoci MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureUpperIntegralSubadditive MeasureUpperIntegralMonotone
  SummableRealFunctionUP AdmissibleDeformationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [admissible_min_distance]: the elementary inequality
    |inf{a, b} - inf{c, d}| <= |a - c| + |b - d|, which makes
    inf{u, v} Lipschitzian in Federer 4.2.2, p. 398. *)
Lemma admissible_min_distance (R : realType) (a b c d : R) :
  `|Num.min a b - Num.min c d| <= `|a - c| + `|b - d|.
Proof.
have h1 := ler_norm (a - c); have h2 := ler_norm (c - a).
have h3 := ler_norm (b - d); have h4 := ler_norm (d - b).
rewrite distrC in h2; rewrite distrC in h4.
rewrite ler_norml.
by case: (leP a b)=> hab; case: (leP c d)=> hcd; apply/andP; split; lra.
Qed.

Section AdmissibleDeformationIndependenceWeight.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).

(** Source for [admissible_weight_min]: the weight inf{u, v} of Federer
    4.2.2, p. 398. *)
Definition admissible_weight_min (u v : X -> R) (x : X) : R :=
  Num.min (u x) (v x).

(** Source for [admissible_weight_min_le_left]: inf{u, v} <= u,
    Federer 4.2.2, p. 398. *)
Lemma admissible_weight_min_le_left (u v : X -> R) x :
  admissible_weight_min u v x <= u x.
Proof. by rewrite /admissible_weight_min ge_min lexx. Qed.

(** Source for [admissible_weight_min_le_right]: inf{u, v} <= v,
    Federer 4.2.2, p. 398. *)
Lemma admissible_weight_min_le_right (u v : X -> R) x :
  admissible_weight_min u v x <= v x.
Proof. by rewrite /admissible_weight_min ge_min lexx orbT. Qed.

(** Source for [admissible_weight_min_weight]: if u and v are
    nonnegative and Lipschitzian, so is inf{u, v}, with
    Lip(inf{u, v}) <= Lip(u) + Lip(v); Federer 4.2.2, p. 398. *)
Lemma admissible_weight_min_weight (u v : X -> R) :
  is_admissible_weight u -> is_admissible_weight v ->
  is_admissible_weight (admissible_weight_min u v).
Proof.
move=> hu hv; split.
  by move=> x; rewrite /admissible_weight_min le_min hu.1 hv.1.
have [Lu [hLu [_ hU]]] := hu.2; have [Lv [hLv [_ hV]]] := hv.2.
have hL : 0 < Lu + Lv by rewrite addr_gt0.
exists (Lu + Lv); split=> //; split; first exact: ltW.
move=> x y _ _.
have h1 := hU x y I I; have h2 := hV x y I I.
rewrite real_line_metric_distanceE in h1 h2 *.
apply: le_trans (admissible_min_distance _ _ _ _) _.
by rewrite mulrDl; exact: lerD.
Qed.

(** Source for [admissible_function_smaller_weight]: if w <= u are
    admissible weights, every u admissible function is w admissible,
    since {w > 0} is contained in {u > 0} and 1/u <= 1/w on {w > 0};
    the case u <= v of Federer 4.2.2, p. 398. *)
Lemma admissible_function_smaller_weight k (u w : X -> R) (f : X -> R_n R k) :
  is_admissible_weight w -> (forall x, w x <= u x) ->
  is_admissible_function u f -> is_admissible_function w f.
Proof.
move=> hw hwu [hLocal hBound hMaj].
have hWU : forall x, admissible_domain w x -> admissible_domain u x.
  by move=> x hx; apply: lt_le_trans hx (hwu x).
split.
- exact: (@metric_local_lipschitz_domain_restriction R XT
    (real_norm_metric_space (inner_norm_real_norm
      (@euclidean_inner_productP R k))) _ _ f hWU hLocal).
- move=> c; have [d hd] := hBound c.
  by exists d=> x hx; apply: hd; exact: hWU.
- have hMajW := @current_ae_differential_majorant_open_restriction R n k
    (admissible_domain u) (admissible_domain w)
    (@admissible_domain_interior R n w hw) hWU f _ hMaj.
  apply: (@measure_almost_everywhere_mono R X
    (@euclidean_lebesgue_measure R n) (euclidean_lebesgue_is_measure R n)
    _ _ _ hMajW)=> x hx hxW.
  have [D [hD hCap]] := hx hxW.
  exists D; split=> //; apply: le_trans hCap _.
  have hux : 0 < u x := hWU x hxW.
  by rewrite lef_pV2 ?posrE.
Qed.
End AdmissibleDeformationIndependenceWeight.

Section AdmissibleDeformationIndependenceCurrent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (fun m => @current_space R h2 n Full hFull m).
Variables u v : X -> R.
Hypothesis hu : is_admissible_weight u.
Hypothesis hv : is_admissible_weight v.
Local Notation w := (admissible_weight_min u v).

(** Source for [admissible_degree_current_min]: if T in N_m(R^n)
    satisfies ||T||{u = 0} = 0, ||T||(u^-m) < oo and the same conditions
    for v, then it satisfies them for w = inf{u, v}, since
    {w = 0} = {u = 0} cup {v = 0} and w^-m <= u^-m + v^-m; Federer
    4.2.2, p. 398. *)
Lemma admissible_degree_current_min m (T : C m) :
  is_admissible_degree_current u T -> is_admissible_degree_current v T ->
  is_admissible_degree_current w T.
Proof.
move=> hTu hTv; split; first exact: hTu.1.
move=> hT.
pose mu := @NormalisedCurrent.measure R h2 n m Full hFull T hT.
have hm : is_measure mu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).
have [hu0 huI] := hTu.2 hT; have [hv0 hvI] := hTv.2 hT.
split.
  apply: (measure_null_subset hm _ (measure_null_union hm hu0 hv0)).
  move=> z; rewrite /= /admissible_weight_min.
  by case: leP=> _ hz; [left|right].
pose a := admissible_weight_integral u hT m.
pose b := admissible_weight_integral v hT m.
have hab : extended_add a b = Some (a + b)%E.
  by rewrite /extended_add ltpinfty_adde_def.
apply: le_lt_trans _ (lte_add_pinfty huI hvI).
apply: le_trans _ (measure_upper_integral_subadditive hm hab
  (lte_add_pinfty huI hvI)).
rewrite /admissible_weight_integral.
apply: (measure_upper_integral_monotone hm).
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm))=> z _.
pose pu := admissible_weight_power u m (set_val z).
pose pv := admissible_weight_power v m (set_val z).
exists (admissible_weight_power w m (set_val z))%:E, (pu + pv)%:E.
split; first exact/real_total_integrand_graph.
split.
  apply/partial_extended_function_add_graph.
  exists pu%:E, pv%:E.
  split; first exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  by rewrite /extended_add /=.
have hpu : 0 <= pu by rewrite /pu exprn_ge0 // invr_ge0 hu.1.
have hpv : 0 <= pv by rewrite /pv exprn_ge0 // invr_ge0 hv.1.
have hwz : admissible_weight_power w m (set_val z) = pu \/
    admissible_weight_power w m (set_val z) = pv.
  rewrite /pu /pv /admissible_weight_power /admissible_weight_min.
  by case: leP=> _; [left|right].
by case: hwz=> ->; rewrite lee_fin ?lerDl ?lerDr.
Qed.

(** Source for [admissible_current_min]: an m dimensional current which
    is both u and v admissible is inf{u, v} admissible, Federer 4.2.2,
    p. 398. *)
Lemma admissible_current_min m (T : C m) :
  is_admissible_current u T -> is_admissible_current v T ->
  is_admissible_current w T.
Proof.
case: m T=> [|j] T /=; first exact: admissible_degree_current_min.
move=> [hTu hBu] [hTv hBv].
by split; exact: admissible_degree_current_min.
Qed.
End AdmissibleDeformationIndependenceCurrent.
