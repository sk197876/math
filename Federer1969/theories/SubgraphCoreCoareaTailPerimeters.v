(** Federer (1969), 4.5.9 (3), p. 494. For a compactly supported
    height, each same-sign infinite-limit locus is contained in
    full-density phases of finite volume and arbitrarily small
    genuine characteristic-current perimeter. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness
  CurrentSpaces CurrentEvaluation CurrentBoundary CurrentMassSealed
  CurrentOpenRestrictionIdentity CurrentSliceFlatLength
  IntegralCurrentClassesUP IntegralCurrentLocalClasses TopologicalGroupUP
  NormalCurrentsUP NormalTopCoefficient EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicCurrent EuclideanCharacteristicLocalNullAgreement
  CurrentCharacteristicComplement EuclideanFundamentalCurrent
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostUP
  MeasureAlmostBasic MeasureDensityPoints MeasureRestriction
  MetricDensities CenteredBallRelations EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext LebesgueScalarMeasure
  SubgraphCurrentHead SubgraphCurrentStatement SubgraphHeightSliceGeometry
  SubgraphHeightLevelPushforward SubgraphCoreCoareaTail
  SubgraphCoreCoareaTailPhase.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreCoareaTailPerimeters.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hP).
Local Notation NX := (inner_norm hP).
Local Notation EZ := (real_norm_metric_space (inner_norm_real_norm hP)).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior
  R (R_n R n) NX x).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of X]).
Local Notation Q A := (measure_density_complement_zero_points Leb V A).
Local Notation coarea_bd h := (@current_boundary R h2 n d setT h).
Local Notation coarea_rect h := (@is_locally_rectifiable_current
  R h2 n setT h d).
Local Notation coarea_cost h := (@CurrentMass.value R h2 n d setT h).
Local Notation Char A hA := (@euclidean_characteristic_current R h2 n A hA).
Local Notation OpenChar h A hA :=
  (@open_euclidean_characteristic_current R h2 n setT h A hA).

(** Source for [subgraph_core_coarea_tail_full_boundary]: equality
    of the two presentations of the whole-space characteristic
    boundary in the passage from (13) to 4.5.4 in Federer 4.5.9 (3). *)
Local Lemma subgraph_core_coarea_tail_full_boundary
    (hU : forall x, setT x -> norm_domain_interior NX setT x)
    (A : set X) (hA : measure_measurable Leb A) (eps : R) :
  coarea_rect hU (coarea_bd hU (OpenChar hU A hA)) ->
  (coarea_cost hU (coarea_bd hU (OpenChar hU A hA)) < eps%:E)%E ->
  coarea_rect hFull (coarea_bd hFull (Char A hA)) /\
  (coarea_cost hFull (coarea_bd hFull (Char A hA)) < eps%:E)%E.
Proof.
have e : hFull = hU := Prop_irrelevance _ _.
case: hU / e.
by rewrite /open_euclidean_characteristic_current
  current_open_restriction_identity.
Qed.

(** Source for [subgraph_core_coarea_tail_complement_boundary]:
    taking the complementary characteristic phase reverses the
    boundary by 4.1.26, as used for the negative tail in 4.5.9 (3). *)
Local Lemma subgraph_core_coarea_tail_complement_boundary (A : set X)
    (hA : measure_measurable Leb A) (hC : measure_measurable Leb (~` A)) :
  coarea_bd hFull (Char (~` A) hC) = - coarea_bd hFull (Char A hA).
Proof.
have e := congr1 (coarea_bd hFull)
  (@euclidean_characteristic_current_complement_sum R h2 n A hA hC).
rewrite linearD /= euclidean_fundamental_current_boundary_zero in e.
apply/eqP; rewrite -subr_eq0 opprK addrC e.
exact: eqxx.
Qed.

(** Source for [subgraph_core_coarea_tail_phase_perimeter]: the
    phase representative required in the perimeter application of
    4.5.4 on p. 494 of Federer 4.5.9 (3). *)
Local Lemma subgraph_core_coarea_tail_phase_perimeter
    (A B : set X) (hA : measure_measurable Leb A) (eps : R) :
  (Leb A < +oo)%E -> B `<=` Q A ->
  coarea_rect hFull (coarea_bd hFull (Char A hA)) ->
  (coarea_cost hFull (coarea_bd hFull (Char A hA)) < eps%:E)%E ->
  exists (P : set X) (hPmeas : measure_measurable Leb P),
    (Leb P < +oo)%E /\ B `<=` P /\
    (forall x, P x ->
      ((1/2 : R)%:E <= upper_metric_density n (measure_restrict Leb P) x)%E) /\
    coarea_rect hFull (coarea_bd hFull (Char P hPmeas)) /\
    (coarea_cost hFull (coarea_bd hFull (Char P hPmeas)) < eps%:E)%E.
Proof.
move=> hFinite hB hRect hMass.
have [hQ [eQ hAE]] := @subgraph_core_coarea_tail_full_phase R n A hA.
have e : Char (Q A) hQ = Char A hA.
  symmetry; apply: current_values_extensional=> phi.
  apply: (@euclidean_characteristic_current_local_null_agreement R h2 n
    A (Q A) setT (~` [set x | A x <-> Q A x]) hA hQ hAE).
  - move=> x _; apply: contrapT=> h; exact: h.
  exact: subsetT _.
exists (Q A), hQ; rewrite e -eQ.
split; first exact: hFinite.
split; first exact: hB.
split; last exact: (conj hRect hMass).
move=> x hx.
exact: (@subgraph_core_coarea_tail_phase_upper_density R n A x hA hx).
Qed.

(** Source for [subgraph_core_coarea_tail_small_perimeter_phases]:
    the phase conditions used for the Hausdorff estimate in Federer
    4.5.9 (3), p. 494. *)
Definition subgraph_core_coarea_tail_small_perimeter_phases (B : set X) :=
  forall eps : R, 0 < eps ->
  exists (P : set X) (hPmeas : measure_measurable Leb P),
    (Leb P < +oo)%E /\ B `<=` P /\
    (forall x, P x ->
      ((1/2 : R)%:E <= upper_metric_density n (measure_restrict Leb P) x)%E) /\
    coarea_rect hFull (coarea_bd hFull (Char P hPmeas)) /\
    (coarea_cost hFull (coarea_bd hFull (Char P hPmeas)) < eps%:E)%E.

Variables (f : X -> R) (T : @current_space R h2 n setT hV n).
Hypothesis hHyp : @subgraph_current_hypotheses R h2 n T f.
Hypothesis hN : @is_normal_current R h2 n setT hV n T.
Variable K : set EZ.
Hypothesis hK : compact K.
Hypothesis hOff : forall x, ~ K x -> f x = 0.
Local Notation hf := (let: And3 hF _ _ := hHyp in hF).
Local Notation level s := (@subgraph_height_level_current R h2 n f hf s).
Local Notation phase s := (@subgraph_height_superlevel R n f s).

(** Source for [subgraph_core_coarea_tail_small_perimeters]: the
    small perimeters chosen in both tails in Federer 4.5.9 (3),
    p. 494. The phases have finite volume and meet the hypotheses
    of the covering theorem 4.5.4 in its positive codimension. *)
Theorem subgraph_core_coarea_tail_small_perimeters (B : set X) :
  (B `<=` [set x | subgraph_current_lower f x = +oo%E] \/
    B `<=` [set x | subgraph_current_upper f x = -oo%E]) ->
  subgraph_core_coarea_tail_small_perimeter_phases B.
Proof.
move=> hSide eps heps.
have hConull := measure_almost_everywhere_true (lebesgue_scalar_is_measure R).
have [hHigh hLow] := @subgraph_core_coarea_tail_normal R h2 d f T hHyp hN
  setT 0 eps heps hConull.
have hKF := @euclidean_distribution_measure_compact_finite R n K hK.
have hLevel (s : R) : coarea_rect hV (coarea_bd hV (level s)) ->
    (coarea_cost hV (coarea_bd hV (level s)) < eps%:E)%E ->
    forall hA : measure_measurable Leb (phase s),
    coarea_rect hFull (coarea_bd hFull (Char (phase s) hA)) /\
    (coarea_cost hFull (coarea_bd hFull (Char (phase s) hA)) < eps%:E)%E.
  move=> hRect hSmall hA.
  have e : level s = OpenChar hV (phase s) hA.
    rewrite /subgraph_height_level_current.
    exact: (congr1 (fun pf => OpenChar hV (phase s) pf)
      (Prop_irrelevance
        (@subgraph_height_superlevel_measurable R n f s hf) hA)).
  rewrite e in hRect hSmall.
  exact: (@subgraph_core_coarea_tail_full_boundary hV (phase s) hA eps
    hRect hSmall).
case: hSide=> hB.
- have [s [hs [_ [hR hM]]]] := hHigh.
  have hA := @subgraph_height_superlevel_measurable R n f s hf.
  have [hRect hSmall] := hLevel s hR hM hA.
  apply: (@subgraph_core_coarea_tail_phase_perimeter (phase s) B hA eps
    _ _ hRect hSmall).
  - apply: le_lt_trans _ hKF; apply: (measure_mono hLeb)=> x hx.
    apply: contrapT=> hN'; move: hx.
    by rewrite /subgraph_height_superlevel /= (@hOff x hN') leNgt hs.
  move=> x hx.
  exact: (@subgraph_core_coarea_tail_high_phase R n f s x (hB x hx)).
have [s [hs [_ [hR hM]]]] := hLow.
have hA := @subgraph_height_superlevel_measurable R n f s hf.
have hC := measure_measurable_complement hA.
have [hRect hSmall] := hLevel s hR hM hA.
have e := @subgraph_core_coarea_tail_complement_boundary (phase s) hA hC.
apply: (@subgraph_core_coarea_tail_phase_perimeter (~` phase s) B hC eps).
- apply: le_lt_trans _ hKF; apply: (measure_mono hLeb)=> x hx.
  apply: contrapT=> hN'; apply: hx.
  by rewrite /subgraph_height_superlevel /= (@hOff x hN') (ltW hs).
- move=> x hx.
  exact: (@subgraph_core_coarea_tail_low_phase R n f s x (hB x hx)).
- rewrite e; apply: (@TopologicalGroupUP.subgroup_inv _ (fun U V => U + V)
    (fun U => - U) 0 (coarea_rect hFull)
    (@locally_rectifiable_current_subgroup R h2 n d setT hFull)).
  exact: hRect.
by rewrite e current_mass_negate.
Qed.

End SubgraphCoreCoareaTailPerimeters.
