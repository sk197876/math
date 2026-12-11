(** Federer (1969), 4.5.9, p. 487. The source vector field of the
    projected last-coordinate contraction is a locally integrable
    observable of the graph differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormClassZeroWhole NormDifferentialLocalAgreement
  NormFiniteLinearBound NormBoundedLinearTopology InnerNorm InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanCompactSourceSeparation SmoothCompactSet
  EuclideanBlockLinearMaps EuclideanHomOperator HomSpaceNormTopology
  HomSpaceTopology EuclideanDifferentialVectorObservable
  CriticalLocalDerivativeBound ExteriorGrading FiniteExteriorPowers
  ExteriorMaps AlternatingForms OneFormIdentification OneCovectorInterior
  Bilinear CurrentCoefficientNorms CurrentDensityUP CurrentMultivectorDual
  MultivectorDualSealed NormDualLocallyIntegrableField
  LocallyBoundedMeasurableFieldIntegrability LipschitzUP
  MetricLocalLipschitzContinuity EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  MeasurableAlmostModification PartialFunctionUP PartialFunctionBasic
  TopologicalBorel BorelFunctionBasic ContinuousBorelPreimages
  BorelRegularMeasureUP
  NormalTopSlab NormalTopForms SubgraphGraphMap SubgraphGraphOrientation
  SubgraphGraphDifferential SubgraphGraphCoordinateForms
  SubgraphDifferentiableAlmost SubgraphLipschitzModification
  SubgraphMassChart SubgraphVerticalContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphVerticalDensityFunction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation EX := (real_norm_metric_space hNX).
Local Notation IZ := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation V := (exterior_power Z d).
Local Notation VN := (@current_vector_mass R h2 n d).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n d).
Local Notation HV := (real_norm_metric_space hVN).
Local Notation HN := (@euclidean_operator_norm R n (n + 1)).
Local Notation hHN := (@euclidean_operator_norm_is_norm R n (n + 1)).
Local Notation HE := (real_norm_metric_space hHN).
Local Notation Y := (@normal_top_height R n).
Local Notation p := (@normal_top_projection R n).
Local Notation last := (@normal_top_last_covector R n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation iota := (@euclidean_first_injection_map R n 1).
Local Notation DG D := (iota + hom_comp (@subgraph_vertical R n) D).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation observe E :=
  (positive_one_covector_interior h2 top (one_form (hom_comp Y E))).

(** Source for [subgraph_vertical_observable_linear]: the map sending
    the graph differential to the projected vertical contraction on
    p. 487 of Federer 4.5.9 is linear. Supporting lemma. *)
Local Lemma subgraph_vertical_observable_linear :
  linear (fun E : Hom Z X => observe E).
Proof.
move=> a E F.
rewrite (hom_postcompose_linear Y) one_form_linear.
exact: ((@positive_one_covector_interior_bilinear R h2 Z d).2 top).
Qed.

(** Source for [subgraph_vertical_observable_bound]: the linear
    observable of the graph differential used on p. 487 of Federer
    4.5.9 is bounded in finite dimension. Supporting lemma. *)
Local Lemma subgraph_vertical_observable_bound :
  exists M : R, 0 <= M /\ forall E, VN (observe E) <= M * HN E.
Proof.
pose O := @HomMap R (Hom Z X) V _
  (introT (asboolP _) subgraph_vertical_observable_linear).
have [k [b hb]] := @hom_space_finite_basis R Z X n (@coordinate_basis R n)
  (@coordinate_basisP R n) (n + 1) (@coordinate_basis R (n + 1))
  (@coordinate_basisP R (n + 1)).
change (norm_bounded_linear HN VN O).
exact: (@norm_finite_linear_bounded R (Hom Z X) V HN VN hHN hVN k b hb O).
Qed.

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation g := (subgraph_graph_map f).
Local Notation rho x := (positive_one_covector_interior h2
  (subgraph_graph_orientation f x) last).
Local Notation delta x := (exterior_power_map (hom_as_linear p) d (rho x)).

(** Source for [subgraph_vertical_observable_value]: at a point of
    differentiability of f, the observable of Dg gives the source
    vector in the formula of Federer 4.5.9, p. 487. Supporting lemma. *)
Local Lemma subgraph_vertical_observable_value x (L : Hom Z R^o) :
  has_norm_differential NZ NA setT f x L -> observe (DG L) = delta x.
Proof.
move=> hL.
have -> : hom_comp Y (DG L) = L.
  apply: hom_ext => v.
  by rewrite hom_compE subgraph_graph_differential_block
    subgraph_join_height ffunE.
by rewrite (@subgraph_vertical_projection_value R h2 d f x L hL).
Qed.

(** Source for [subgraph_vertical_projected_density]: the coefficient
    field of the projected vertical contraction of Federer 4.5.9,
    p. 487, satisfies exactly the locally integrable density conditions
    of 4.1.7. Its measurability uses the conull derivative domain and
    the measurable differential of 3.1.1, pp. 209–211. *)
Lemma subgraph_vertical_projected_density :
  @is_locally_integrable_current_density R h2 n d Leb (fun x => delta x).
Proof.
pose O := @HomMap R (Hom Z X) V _
  (introT (asboolP _) subgraph_vertical_observable_linear).
have [M [hM hB]] := subgraph_vertical_observable_bound.
have hObs : continuous (fun E : HE => (observe E : HV)).
  change (continuous (fun E : HE => (O E : HV))).
  apply: (@norm_bounded_linear_continuous R (Hom Z X) V HN VN hHN hVN O).
  by exists M.
have hZero := norm_continuous_whole_class_zero
  (metric_local_lipschitz_continuous_whole (federer_4_5_9_1_lipschitz hLip)).
pose J := euclidean_differential_postcompose g (fun E => (observe E : HV)).
have hm := euclidean_lebesgue_is_measure R n.
have hCommon : measure_almost_equal Leb J
    (partial_function_total (fun x : Z => (delta x : HV))).
  apply: (measure_almost_everywhere_mono hm _
    (subgraph_differentiable_almost hLip)) => x [L hL].
  exists (delta x); split; last by [].
  apply: (euclidean_differential_postcompose_graph _ _ _ _).2.
  exists (DG L); split.
    exact: subgraph_graph_differential hL.
  exact: subgraph_vertical_observable_value hL.
have hJ : is_measure_measurable_function Leb J.
  constructor.
    apply: (measure_almost_everywhere_mono hm _ hCommon) => x [v [hv _]].
    by exists v.
  move=> S hS; apply: (@euclidean_distribution_measure_borel R n).
  exact: (euclidean_differential_postcompose_borel hZero
    (continuous_borel_function hObs) (open_borel_set hS)).
apply: (@norm_dual_locally_integrable_field R Z (A_m Z R^o d) V NZ
  (@current_form_comass R h2 n d) VN hNZ
  (@current_form_comass_real_norm R h2 n d) hVN
  (@MultivectorDual.evaluation R Z d)
  (@current_multivector_continuous_dual R h2 n d)
  (@current_multivector_weak_opens R n d) (@current_multivector_weak_laws R n d)
  Leb (fun x => delta x)).
apply: (@locally_bounded_measurable_field_locally_integrable R n V VN hVN
  (fun x => delta x)).
  exact: (@measurable_function_almost_equal R Z HV Leb hm J _ hJ hCommon).
move=> K.
have [c [hc hK]] := norm_compact_source_radius (smooth_compact_is_compact K).
pose r := c + 1.
have hr : 0 < r by rewrite /r addr_gt0.
pose ft := subgraph_lipschitz_modification f r.
pose gt := subgraph_graph_map ft.
have [L [hL [hL0 hGt]]] := subgraph_modification_metric_lipschitz hLip hr.
exists (M * L); split; first by rewrite mulr_ge0.
move=> x hx.
have [hd|hd] := pselect (exists D : Hom Z R^o,
    has_norm_differential NZ NA setT f x D); last first.
  rewrite (subgraph_graph_orientation_undefined hd)
    (lin0 ((@positive_one_covector_interior_bilinear R h2 X d).1 last)) linear0.
  by rewrite (real_seminorm_zero hVN.1) mulr_ge0.
have [D hD] := hd.
have hxR : NZ x < r.
  apply: (le_lt_trans (hK x hx)); by rewrite /r ltrDl.
have hDt : has_norm_differential NZ NA setT ft x D.
  apply: (@norm_differential_local_agreement R Z R^o NZ NA hNZ
    setT setT f ft x D (r - NZ x)) hD.
  - by rewrite subr_gt0.
  - by [].
  - move=> v hv _; symmetry; apply: subgraph_lipschitz_modification_agree.
    apply: (le_trans (real_seminorm_triangle hNZ.1 _ _)); by lra.
have hBound v : NX (DG D v) <= L * NZ v.
  apply: (@critical_local_lipschitz_differential_bound R Z X NZ NX hNZ hNX
    setT setT gt x (DG D) L); first exact: subgraph_graph_differential hDt.
    exact: norm_full_domain_interior.
  move=> a b _ _; have := hGt a b Logic.I Logic.I.
  by rewrite !inner_metric_distanceE.
have hOp : HN (DG D) <= L.
  apply: hom_operator_norm_least; [exact: hL0|exact: hBound].
rewrite -(subgraph_vertical_observable_value hD).
exact: le_trans (hB _) (ler_wpM2l hM hOp).
Qed.

End SubgraphVerticalDensityFunction.
