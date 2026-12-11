(** Federer (1969), 4.2.13, p. 410, as used in 4.2.26, p. 431.
    On a fixed positive weight cutoff, the cubical retraction images
    of compact distance tubes decrease to a Hausdorff null set. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct InnerMetric InnerOwnNormTopology
  MetricSubsetBackground CompactMetricSubset MetricSetDistanceUP
  MetricSetDistanceSealed
  MetricSetDistanceBasic MetricSetDistanceClosure MetricSetDistanceContinuity
  LipschitzUP LipschitzBasic LipschitzNeighbourhoodRetractionContinuous
  LipschitzNeighbourhoodRetractBasic
  IsotropyGroupTopology RealOpenIntervals ArchimedeanReciprocal
  ExtendedRealOrderLimit
  MeasureUP MeasureBasic MeasureAlmostBasic HausdorffMeasure NullLipschitzArea
  AdmissibleDeformationUP AdmissibleDeformationPushforward
  IntegralGeometricDeformationMap IntegralGeometricDeformationChoice
  CubicalRetraction CubicalRetractionSymmetry
  NuDeformationIntegralGeometricTube NuDeformationIntegralGeometricImageFinite.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricCutoffTubes.
Variable R : realType.
Variables n j : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ET := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R ET m).
Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Hypotheses (hgK : cancel g gi) (hgiK : cancel gi g).
Variable eps : R.
Hypothesis heps : 0 < eps.
Variable a : X.
Hypothesis hmn : (m < n)%N.
Local Notation Phi := (integral_geometric_chart g eps).
Local Notation Psi := (integral_geometric_unchart gi eps).
Local Notation v := (integral_geometric_weight g eps a m).
Local Notation F := (integral_geometric_retraction g gi eps a m).
Local Notation sigma := (@cubical_retraction R n m).
Local Notation u := (@cubical_retraction_weight R n m).
Variables W K : set XT.
Hypothesis hKe : K !=set0.
Variable r : R.
Local Notation d := (@MetricSetDistance.value R XT K hKe).
Local Notation hd := (@MetricSetDistance.laws R XT K hKe).

(** Source for [nu_deformation_integral_geometric_cutoff_tube]:
    a closed distance tube intersected with the source compact and
    positive weight cutoff of the projection in 4.2.13, p. 410. *)
Definition nu_deformation_integral_geometric_cutoff_tube k : set XT :=
  W `&` [set x : XT | r <= v x] `&` [set x : XT | d x <= k.+1%:R^-1].

Local Notation D := (W `&` [set x : XT | r <= v x]).
Local Notation Q := (@metric_subset R XT D).
Local Notation f := (fun x : Q => F (val x) : XT).
Local Notation C k := ([set x : Q | d (val x) <= k.+1%:R^-1]).

(** Source for [nu_deformation_integral_geometric_cutoff_tube_images]:
    the compact image at the positive cutoff in Federer 4.2.13,
    p. 410, and its small neighbourhood images for the modular
    approximation of 4.2.26, p. 431. *)
Theorem nu_deformation_integral_geometric_cutoff_tube_images :
  compact W -> closed K -> 0 < r ->
  H (sigma @` [set y | (exists2 x, K x & a + Phi x = y) /\ 0 < u y]) = 0%E ->
  (forall k, @compact XT (F @`
    nu_deformation_integral_geometric_cutoff_tube k)) /\
  extended_decreases_to
    (fun k => H (F @` nu_deformation_integral_geometric_cutoff_tube k)) 0%E.
Proof.
move=> hW hK hr hNull.
have hv := integral_geometric_weight_admissible hg heps a hmn.
have hAd := integral_geometric_retraction_admissible hg hgi hgK hgiK heps a hmn.
have hDv : D `<=` admissible_domain v.
  by move=> x [_ hx]; exact: lt_le_trans hr hx.
have hf : continuous f.
  have [hLoc _ _] := hAd.
  have hLocal := @metric_local_lipschitz_on_subset R XT XT
    (admissible_domain v) D F hDv hLoc.
  exact: (@metric_local_lipschitz_subdomain_continuous R XT XT D F hLocal).
have hDc : @compact XT D.
  apply: compact_closedI hW _.
  exact: ((@continuous_closedP XT (real_line_metric R) v).1
    (@admissible_weight_continuous R n v hv) _ (@closed_ge R r)).
have hQc := compact_metric_subset_whole hDc.
have hdc := metric_set_distance_continuous hd.
have hCu k : @closed Q (C k).
  have hC : continuous (fun x : Q => (d (val x) : real_line_metric R)).
    move=> x.
    exact (@continuous_comp Q XT (real_line_metric R) val d x
      (@metric_subset_inclusion_continuous R XT D x) (hdc (val x))).
  exact: ((@continuous_closedP Q (real_line_metric R) _).1 hC
    _ (@closed_le R k.+1%:R^-1)).
have hCc k : @compact Q (C k).
  by rewrite -[C k]setTI; exact: compact_closedI hQc (hCu k).
have hCdec k l : (k <= l)%N -> C l `<=` C k.
  move=> hkl x hx; apply: le_trans hx _.
  by rewrite lef_pV2 ?posrE ?ltr0Sn // ler_nat ltnS.
have hImage k : f @` C k = F @` nu_deformation_integral_geometric_cutoff_tube k.
  apply/seteqP; split=> [y [x hx <-] | y [x [hx hxd] <-]].
  - exists (val x)=> //; split; first exact: set_valP.
    exact: hx.
  exists (exist _ x (mem_set hx)) => //.
split.
  move=> k; rewrite -hImage.
  exact: continuous_compact (@continuous_subspaceT Q XT (C k) f hf) (hCc k).
have eH A : @hausdorff_measure R XT m A = H A.
  by rewrite inner_own_norm_hausdorff.
have hFin : (@hausdorff_measure R XT m (f @` C 0%N) < +oo)%E.
  rewrite eH hImage.
  have [rho hRho] := admissible_compact_norm_bound hW.
  apply: (@nu_deformation_integral_geometric_image_finite R n j
    g gi hg hgi eps heps a hmn _ rho).
  - by move=> x [[hx _] _]; exact: hRho x hx.
  by move=> x [hx _]; exact: hDv x hx.
have hI0 : @hausdorff_measure R XT m (f @` (\bigcap_k C k)) = 0%E.
  rewrite eH.
  have [L [_ hL]] := integral_geometric_unchart_inner_lipschitz hgi heps.
  apply: (measure_null_subset (@hausdorff_measure_is_measure R ET m) _
    (null_hausdorff_lipschitz_image hL hNull)).
  move=> y [x hx <-].
  have hDist : d (val x) = 0.
    apply/eqP; rewrite eq_le (metric_set_distance_nonnegative hd) andbT.
    rewrite leNgt; apply/negP=> hPos.
    have [k hk] := real_reciprocal_below hPos.
    have hk' : d (val x) <= k.+1%:R^-1 := hx k Logic.I.
    by move: hk'; rewrite leNgt hk.
  have hKx : K (val x).
    apply: hK.
    exact: (metric_set_distance_zero_closure hd _).1 hDist.
  have hux : 0 < u (a + Phi (val x)).
    rewrite -(integral_geometric_weight_pos g eps a hmn).
    exact: hDv _ (set_valP x).
  exists (sigma (a + Phi (val x)))=> //.
  exists (a + Phi (val x))=> //; split; first by exists (val x).
  exact: hux.
have hLim := nu_deformation_integral_geometric_tube_images
  hCc hCu hCdec hf hFin hI0.
have eMass : (fun k => @hausdorff_measure R XT m (f @` C k)) =
    (fun k => H (F @` nu_deformation_integral_geometric_cutoff_tube k)).
  by apply: funext=> k; rewrite eH hImage.
by rewrite -eMass.
Qed.
End NuGeometricCutoffTubes.
