(** Federer 4.1.31(2), pp. 389–390. In the counterexample in the
    project errata, the bounded open subgraph has a flat characteristic
    current in the whole plane. Its boundary is a flat cycle by
    4.1.7, p. 356, and 4.1.12, p. 368. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module lra.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanRealPlane EuclideanCantorProduct CantorSquareCompactMass
  RealMetricBackground RealTrigonometrySealed RealTrigonometryBasic
  MetricCartesianProductUP LipschitzUP NormMetricScaleContinuity ContinuousStrictOrderNeighbourhood
  MeasureUP BorelRegularMeasureUP EuclideanLebesgueDimensions MetricDiameter CoveringFamilyUP
  CompactSetDistanceProfile CompactMetricBounded MetricBoundedClosureLaws
  CurrentSpaces CurrentBoundary CurrentBoundarySquared EuclideanCharacteristicCurrent
  FlatCurrentsUP CurrentBoundedCharacteristicFlat CurrentLocallyFlatBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section Subgraph.
Variable R : realType.
Local Notation E := ([the metricType R of inner_metric_space (@euclidean_inner_productP R 2)]).
Local Notation L := ([the metricType R of real_line_metric R]).
Local Notation X := (R_n R 2).
Local Notation fstp := (@euclidean_real_plane_first R).
Local Notation sndp := (@euclidean_real_plane_second R).
Local Notation pair := (@euclidean_real_plane_pair R).
Local Notation sine := (@RealTrigonometry.sine R).

(** Source for [reciprocal_sine_subgraph]: the project's counterexample
    to the ambient comparison in Federer 4.1.31(2), p. 389, uses this
    bounded open region below the graph of sin(1/x). *)
Definition reciprocal_sine_subgraph : set E :=
  [set z | 0 < fstp z /\ fstp z < 1 /\ -2 < sndp z /\ sndp z < 2 /\
    sndp z < sine ((fstp z)^-1)].

(** Source for [reciprocal_sine_subgraph_open]: all five strict
    inequalities defining the subgraph persist near each of its points.
    See Federer 4.1.31(2), pp. 389–390. *)
Lemma reciprocal_sine_subgraph_open : open reciprocal_sine_subgraph.
Proof.
have ht := @euclidean_real_plane_is_metric_product R.
have hFirst : continuous (fun z:E => (fstp z:real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R E L fstp 1 (@ler01 R)) => z w.
  exact: (metric_product_first_nonexpanding ht).2 z w Logic.I Logic.I.
have hSecond : continuous (fun z:E => (sndp z:real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R E L sndp 1 (@ler01 R)) => z w.
  exact: (metric_product_second_nonexpanding ht).2 z w Logic.I Logic.I.
have hSin : continuous (fun t:L => (sine t:real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R L L sine 1 (@ler01 R)) => s t.
  rewrite !real_line_metric_distanceE mul1r; exact: (@real_sine_nonexpanding R s t).
rewrite openE => z [hx0 [hx1 [hy0 [hy1 hy]]]].
have hInv : {for z, continuous (fun w:E => ((fstp w)^-1 : real_line_metric R))}.
  exact: (@continuousV R E (fun w => (fstp w:R^o)) z (lt0r_neq0 hx0) (hFirst z)).
have hTop : {for z,continuous (fun w:E => (sine ((fstp w)^-1):real_line_metric R))}.
  exact: continuous_comp hInv (hSin ((fstp z)^-1)).
have hConst (c:R) : {for z,continuous (fun _:E => (c:real_line_metric R))}.
  exact: (@cst_continuous E (real_line_metric R) c z).
apply: filterI; first exact: (@continuous_strict_order_neighbourhood R E
  (fun _ => 0) fstp z (hConst 0) (hFirst z) hx0).
apply: filterI; first exact: (@continuous_strict_order_neighbourhood R E
  fstp (fun _ => 1) z (hFirst z) (hConst 1) hx1).
apply: filterI; first exact: (@continuous_strict_order_neighbourhood R E
  (fun _ => -2) sndp z (hConst (-2)) (hSecond z) hy0).
apply: filterI; first exact: (@continuous_strict_order_neighbourhood R E
  sndp (fun _ => 2) z (hSecond z) (hConst 2) hy1).
exact: (@continuous_strict_order_neighbourhood R E sndp (fun w => sine ((fstp w)^-1))
  z (hSecond z) hTop hy).
Qed.

(** Source for [reciprocal_sine_subgraph_bounded]: the closed rectangle
    [0,1] x [-2,2] contains the original subgraph.
    See Federer 4.1.31(2), pp. 389–390. *)
Lemma reciprocal_sine_subgraph_bounded : metric_set_bounded reciprocal_sine_subgraph.
Proof.
pose B : set E := euclidean_cantor_product `[0%R,1%R] `[(-2)%R,2%R].
have hB : compact B := euclidean_cantor_product_compact
  (@segment_compact R 0 1) (@segment_compact R (-2) 2).
have hNe : B !=set0.
  exists (pair 0 0); change ((0 <= fstp (pair 0 0) <= 1) /\ (-2 <= sndp (pair 0 0) <= 2)).
  have ht := @euclidean_real_plane_is_metric_product R.
  rewrite (metric_product_first_pair ht) (metric_product_second_pair ht).
  split; apply/andP; split; lra.
pose C : compact_metric_set E := exist _ B (mem_set (conj hB hNe)).
apply: (@metric_bounded_subset R E reciprocal_sine_subgraph B); last exact: compact_metric_diameter_finite C.
move=> z [hx0 [hx1 [hy0 [hy1 _]]]].
split; apply/andP; split; exact: ltW.
Qed.

(** Source for [reciprocal_sine_subgraph_measurable]: the Lebesgue
    measurability required in 4.1.26, pp. 383–384, follows from openness. *)
Lemma reciprocal_sine_subgraph_measurable :
  measure_measurable (@euclidean_lebesgue_measure R 2) reciprocal_sine_subgraph.
Proof. exact: (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R 2)
  reciprocal_sine_subgraph_open). Qed.

Variable h2 : (1+1:R)!=0.
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun x (_:True) => norm_full_domain_interior
  (inner_norm (@euclidean_inner_productP R 2)) x).
Local Notation T := (@euclidean_characteristic_current R h2 2
  reciprocal_sine_subgraph reciprocal_sine_subgraph_measurable).

(** Source for [reciprocal_sine_subgraph_flat_cycle]: the actual
    boundary of the characteristic plane current is a flat cycle. This
    assertion concerns flatness and the vanishing of its boundary.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem reciprocal_sine_subgraph_flat_cycle :
  @is_flat_current R h2 2 2 Full hFull T /\
  @is_flat_current R h2 2 1 Full hFull (@current_boundary R h2 2 1 Full hFull T) /\
  @current_boundary R h2 2 0 Full hFull (@current_boundary R h2 2 1 Full hFull T)=0.
Proof.
have hFlat := @current_bounded_characteristic_flat R h2 2 reciprocal_sine_subgraph
  reciprocal_sine_subgraph_measurable reciprocal_sine_subgraph_bounded.
split; first exact hFlat.
split; first exact: (@flat_current_boundary R h2 2 1 Full hFull T hFlat).
exact: (@current_boundary_squared R h2 2 0 Full hFull T).
Qed.
End Subgraph.
