(** Menne (2012), proof of 5.7(7), p. 30. The
    coordinate projection has the Jacobian of its
    restriction to the plane. Apply 3.13 using a frame
    of that plane and the adjoint of the projection. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates TensorUP Hom HomInner HomSpaceTopology InnerMetric InnerNorm InnerProductLaws
  EuclideanLinearJacobian EuclideanHomOperator EuclideanRectangularAdjoint
  Adjoint AdjointUP AdjointLaws OrthogonalMaps ProjectionNorm MetricSubsetBackground RealMetricBackground
  MeasureUP MeasureDensity RadonMeasureUP ContinuousRadonDensity SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardJacobians
  AllardProjectionFormula AllardImageVarifoldMaps AllardProjectionGapDecomposition
  AllardVarifolds AllardImageVarifoldConstruction.
From Menne2012 Require Import ProjectionJacobianEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DefectProjectionJacobian.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R n).
Local Notation F := (R_n R m).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation Q := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation C := (@euclidean_inner_product R m).
Local Notation adj L := (euclidean_rectangular_adjoint L).
Local Notation GB := (grassmann_bundle R n m).
Local Notation X := (inner_metric_space P).
Variable p : Hom E F.
Hypothesis projection_p : is_orthogonal_projection B C (hom_as_linear p).

Definition menne_defect_bundle_jacobian (z : GB) : R :=
  euclidean_linear_jacobian m (hom_comp p (set_val z.2 : Hom E E)).

Theorem menne_defect_bundle_jacobian_lower (z : GB) epsilon :
  0 <= epsilon ->
  euclidean_operator_norm ((set_val z.2 : Hom E E) - hom_comp (adj p) p) <= epsilon ->
  1 - m%:R * epsilon^+2 <= menne_defect_bundle_jacobian z.
Proof.
move=> nonnegative_e small_tilt.
have [t [isometry_t adjoint_t]] := projection_p.
pose S := (set_val z.2 : Hom E E).
have [u [s [_ frame_s isometry_s values_s [factor_s _]]]] :=
  orthogonal_projector_frame_map (projection_grassmannP z.2).
have s_factor : S = hom_comp (hom_of_linear s) (adj (hom_of_linear s)).
  apply: hom_ext=> x.
  rewrite hom_compE hom_of_linearE factor_s.
  congr (s _).
  apply: (@inner_vectors_ext R F C Q)=> y.
  by rewrite (inner_adjointP Q P (@coordinate_basisP R m) s)
    euclidean_rectangular_adjoint_pairing hom_of_linearE.
have p_adjoint : p = adj (hom_of_linear t).
  apply: hom_ext=> x.
  have eq_p := adjoint_unique (@euclidean_inner_productP R m) adjoint_t
    (euclidean_rectangular_adjoint_pairing (hom_of_linear t)).
  exact: eq_p x.
have t_adjoint : adj p = hom_of_linear t.
  apply: hom_ext=> x.
  have reverse_t := @adjoint_reverse R F E C B (@euclidean_inner_productP R m) P
    t (hom_as_linear p) adjoint_t.
  have eq_t := adjoint_unique P (euclidean_rectangular_adjoint_pairing p)
    reverse_t.
  exact: eq_t x.
rewrite /menne_defect_bundle_jacobian frame_s
  (jacobian_frame_projector_factor p isometry_s values_s) p_adjoint.
apply: (@menne_projection_jacobian_lower_bound R m n (hom_of_linear s) (hom_of_linear t)
  epsilon isometry_s isometry_t nonnegative_e).
by rewrite -s_factor -p_adjoint -t_adjoint.
Qed.

Lemma menne_defect_bundle_jacobian_bounds (z : GB) :
  0 <= menne_defect_bundle_jacobian z <= 1.
Proof.
pose S := (set_val z.2 : Hom E E).
pose L := hom_comp p S.
change (0 <= euclidean_linear_jacobian m L <= 1).
apply/andP; split; first exact: euclidean_linear_jacobian_nonnegative.
have norm_bound : euclidean_operator_norm L <= 1.
  apply: hom_operator_norm_least; first exact: ler01.
  move=> x; rewrite hom_compE mul1r.
  have hS := projection_grassmannP z.2.
  have hs := (@allard_projector_nonexpansion R n S
    (orthogonal_projector_idempotent hS) (orthogonal_projector_symmetric hS) x).1.
  exact: le_trans (@orthogonal_projection_norm_bound R E F B C P Q
    (hom_as_linear p) projection_p (S x)) hs.
exact: le_trans (euclidean_linear_jacobian_bound m L)
  (exprn_ile1 m (hom_operator_norm_nonnegative _ _ _ _) norm_bound).
Qed.

Lemma menne_defect_bundle_jacobian_continuous :
  continuous (menne_defect_bundle_jacobian : GB -> real_line_metric R).
Proof.
pose HE := inner_metric_space (hom_inner_productP P P (@coordinate_basisP R n)).
pose HF := inner_metric_space (hom_inner_productP P Q (@coordinate_basisP R n)).
apply: (@jacobian_param_continuous R n m m GB (fun _ => (p : HF))
  (fun z : GB => (set_val z.2 : HE))).
- exact: cst_continuous.
- move=> z.
  exact: (continuous_comp (@grassmann_bundle_plane_continuous R n m z)
    (@metric_subset_inclusion_continuous R HE (orthogonal_projectors R n m) z.2)).
- move=> z; exact: projection_grassmannP.
Qed.

Definition menne_defect_jacobian_measure (V : set GB -> \bar R) : set X -> \bar R :=
  varifold_weight (measure_with_density V (real_total_integrand menne_defect_bundle_jacobian)).

Theorem menne_defect_jacobian_measure_radon (V : set GB -> \bar R) :
  is_varifold V ->
  is_measure (menne_defect_jacobian_measure V) /\ is_radon_measure (menne_defect_jacobian_measure V).
Proof.
move=> [measure_V radon_V].
apply: allard_3_1; split.
- exact: (@measure_with_density_is_measure R GB V measure_V _
    (@continuous_radon_density_nonnegative R GB V measure_V menne_defect_bundle_jacobian
      (fun z => (andP (menne_defect_bundle_jacobian_bounds z)).1))).
- apply: (@continuous_radon_density_radon R GB V measure_V radon_V menne_defect_bundle_jacobian
    menne_defect_bundle_jacobian_continuous
    (fun z => (andP (menne_defect_bundle_jacobian_bounds z)).1)
    (@grassmann_bundle_closed_layer R n m) (@grassmann_bundle_open_layer R n m)
    (@grassmann_bundle_closed_layer_compact R n m) (@grassmann_bundle_open_layer_open R n m)).
  + move=> j z hz; exact: ltW.
  + move=> z hz; have [j _ hj] := @grassmann_bundle_open_layer_cover R n m z hz.
    by exists j => //; exact: ltW.
  + exact: (@grassmann_bundle_open_layer_cover R n m).
Qed.

End DefectProjectionJacobian.
