(** Allard (1972), end of the proof of 5.2(2)(b), p. 447.
    Equality on the closed radial cuts of all angular
    coordinate windows determines the measure on the
    punctured ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormalization HilbertFormCompactness
  RealMetricBackground MetricSubsetBackground MetricSubsetSeparability
  EuclideanMetricSeparability EuclideanCoordinateMetric SeparableMetricBaseConstruction
  MeasureUP MeasureBasic MeasureRestriction OpenSubspaceMeasure
  TopologicalBorel BorelRegularMeasureUP BorelRegularRestriction
  ContinuousBorelPreimages.
From Allard Require Import AllardRadialCumulativeMeasures
  AllardPolarOpenBasis AllardFiniteMeasureBasis AllardConicalRayAgreement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PolarMeasureAgreement.
Variables (R : realType) (n : nat) (b : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation S := (real_line_metric R).
Local Notation dir := (inner_normalize IP).
Local Notation A := [set x : X | 0 < N x < b].
Local Notation T := (@metric_subset R X A).
Local Notation inc := (set_val : T -> X).
Local Notation radius := (fun x : T => (N (inc x) : S)).
Local Notation box := (@allard_polar_box R n b).
Local Notation angle lo hi := [set x : X | forall i, lo i < dir x i < hi i].
Variables (mu nu : set T -> \bar R).

Theorem allard_finite_radial_angular_agreement :
  0 < b ->
  is_measure mu -> is_measure nu -> is_borel_regular_measure mu ->
  is_borel_regular_measure nu -> (mu setT < +oo)%E -> (nu setT < +oo)%E ->
  (forall r lo hi, 0 < r < b ->
    mu [set z : T | N (inc z) <= r /\ angle lo hi (inc z)] =
    nu [set z : T | N (inc z) <= r /\ angle lo hi (inc z)]) -> mu = nu.
Proof.
move=> b0 measure_mu measure_nu regular_mu regular_nu finite_mu finite_nu same_ray.
have continuous_radius : continuous radius.
  move=> x; exact: (continuous_comp (@metric_subset_inclusion_continuous R X A x)
    (@allard_base_radius_continuous R n (inc x))).
have equal_box s t lo hi : mu (box s t lo hi) = nu (box s t lo hi).
  pose D := inc @^-1` angle lo hi.
  have same_D : D = box 0 b lo hi.
    apply/seteqP; split=> x.
    - by move=> Dx; split; first exact: (set_valP x).
    - by move=> [_ Dx].
  have borel_D : borel_set D.
    rewrite same_D; exact: (@open_borel_set T _ (@allard_polar_box_open R n b 0 b lo hi)).
  have measure_muD := measure_restrict_is_measure measure_mu D.
  have measure_nuD := measure_restrict_is_measure measure_nu D.
  have regular_muD := borel_regular_restrict_borel measure_mu regular_mu borel_D.
  have regular_nuD := borel_regular_restrict_borel measure_nu regular_nu borel_D.
  have finite_muD : (measure_restrict mu D setT < +oo)%E.
    rewrite /measure_restrict setIT.
    exact: le_lt_trans (measure_mono measure_mu (subsetT D)) finite_mu.
  have finite_nuD : (measure_restrict nu D setT < +oo)%E.
    rewrite /measure_restrict setIT.
    exact: le_lt_trans (measure_mono measure_nu (subsetT D)) finite_nu.
  have rays r : 0 < r < b ->
      measure_restrict mu D [set x | radius x <= r] =
      measure_restrict nu D [set x | radius x <= r].
    by move=> range; rewrite /measure_restrict setIC; exact: same_ray.
  have intervals := @allard_radial_measures_agree_on_open_interval R T b
    (measure_restrict mu D) (measure_restrict nu D) radius b0 continuous_radius
    (fun x => set_valP x) measure_muD measure_nuD regular_muD regular_nuD
    finite_muD finite_nuD rays s t.
  by rewrite /measure_restrict setIC in intervals.
have total_box : box 0 b (fun _ => -2) (fun _ => 2) = setT.
  apply/seteqP; split=> // x _; split; first exact: set_valP x.
  have /andP [r0 _] : 0 < N (inc x) < b := set_valP x.
  have nonzero : inc x != 0 by move: r0; rewrite inner_norm_gt0.
  move=> i; have bound := @euclidean_coordinate_norm_bound R n i (dir (inc x)).
  rewrite (inner_normalize_norm IP nonzero) in bound.
  have one_two : (1 : R) < 2 by rewrite ltr1n.
  have h : `|dir (inc x) i| < 2 := le_lt_trans bound one_two.
  by move: h; rewrite ltr_norml.
have equal_total : mu setT = nu setT by rewrite -total_box; exact: equal_box.
have [D [countable_D dense_D]] := @metric_subset_separable R X A (euclidean_metric_separable R n).
have [U basis_U] := @separable_metric_countable_base_exists R T D countable_D dense_D.
pose P := [set B : set T | exists s t lo hi, B = box s t lo hi].
apply: (@allard_finite_borel_regular_agreement_on_basis R T mu nu U P basis_U
  _ _ _ measure_mu measure_nu regular_mu regular_nu finite_mu finite_nu equal_total).
- by move=> B [s [t [lo [hi ->]]]]; exact: allard_polar_box_open.
- move=> B C [s [t [lo [hi ->]]]] [s' [t' [lo' [hi' ->]]]].
  rewrite allard_polar_box_intersection.
  by eexists _, _, _, _.
- move=> O open_O x Ox.
  have [s [t [lo [hi [in_box subset_box]]]]] := allard_polar_box_refines open_O Ox.
  by exists (box s t lo hi); split; [exists s, t, lo, hi|split].
- by move=> B [s [t [lo [hi ->]]]]; exact: equal_box.
Qed.

End PolarMeasureAgreement.
