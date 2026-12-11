(** Allard (1972), 4.6(2), p. 438, for a flat support.
    The coordinates of the normal projection are the
    defining functions. Their kernels contain almost
    every varifold plane. Equality of dimensions then
    identifies that plane with the support plane. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions cardinality reals ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness Hom MetricSubsetBackground RealNormUP NormDifferentialUP
  EuclideanScalarCoordinateMaps FiniteCoordinates NormFiniteLinearBound
  ModuleQuotient GrassmannSubspaces GrassmannDimensionInclusion
  MeasureUP MeasureBasic MeasureSupport MeasureSupportLaws MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardLinearSupportTangency
  AllardOrthogonalProjectors AllardOrthogonalComplement AllardPlaneCarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatSupportTangency.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp P).
Local Notation F := [set x : X | P x = x].
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation mu := (varifold_weight ambient).
Local Notation eta := (@allard_local_total_first_variation R n k U V).

Theorem allard_4_6_2_flat_support_tangency :
  open U -> allard_local_varifold V ->
  (forall C : set X, compact C -> C `<=` U -> (eta C < +oo)%E) ->
  mu (~` F) = 0%E -> measure_almost_everywhere V [set z : L | (inc z).2 = T].
Proof.
move=> open_U is_V finite_V carried.
have measure_V := is_V.1.
have measure_mu := allard_local_weight_is_measure is_V.
have closed_F := @allard_plane_carrier_closed R n k T.
have support_F : measure_support mu `<=` F.
  move=> x sx; apply: contrapT=> Fx.
  have pos := (measure_support_positive_neighborhood measure_mu (measure_support_specification mu) x).1
    sx (~` F) (closed_openC closed_F) Fx.
  change (is_true ((0 < mu (~` F))%E)) in pos.
  by move: pos; rewrite carried ltxx.
pose lin (i : 'I_n) := hom_comp (@euclidean_scalar_coordinate_map R n i) Q.
pose on_eq (i : 'I_n) := [set z : L | forall w : E,
  lin i ((set_val (inc z).2 : Hom E E) w) = 0].
have one i : measure_almost_everywhere V (on_eq i).
  apply: (@allard_4_6_2_linear_support_tangency R n k U V (lin i) open_U is_V finite_V).
  - exact: (@norm_finite_linear_bounded R E R^o _ _ hN hAbs n
      (@coordinate_basis R n) (@coordinate_basisP R n) (lin i)).
  - move=> x sx; have fixed : P x = x := support_F x sx.
    by rewrite /lin hom_compE /Q orthogonal_projector_perpE fixed subrr linear0.
have every := @measure_almost_everywhere_countable R L [the choiceType of 'I_n] V measure_V
  setT on_eq (countableP _) (fun i _ => one i).
apply: (measure_almost_everywhere_mono measure_V _ every)=> z z_eq.
pose S := (inc z).2.
pose A := (set_val S : Hom E E).
have normal_zero w : Q (A w) = 0.
  apply/ffunP=> i; have value := z_eq i Logic.I w.
  change ((Q (A w)) i = 0) in value.
  by rewrite [RHS]ffunE; exact: value.
have image_S : grassmann_val (projector_subspace R n k S) `<=` grassmann_val (projector_subspace R n k T).
  move=> v /projector_subspaceE [w <-]; apply/projector_subspaceE.
  exists (A w); move: (normal_zero w); rewrite /Q orthogonal_projector_perpE=> /eqP.
  by rewrite subr_eq0 eq_sym=> /eqP.
have equal : projector_subspace R n k S = projector_subspace R n k T.
  apply: grassmann_ext=> v; exact: grassmann_equal_dimension_inclusion image_S v.
exact: (can_inj (@subspace_projectorK R n k) equal).
Qed.

End FlatSupportTangency.
