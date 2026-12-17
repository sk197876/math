(** Federer (1969), 4.3.3, p. 440: point-current formulas for
    the slice of a top-degree current of compact summable density. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorDeterminant EuclideanLinearMaps
  AlternatingPairing MultivectorDualSealed CurrentSpaces CurrentDirac CurrentDiracDensity
  CurrentOpenRestriction CurrentDomain CurrentDensityAction SmoothCompactSet EuclideanFullDomainMeasure
  CurrentCoefficientNorms EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP
  BaireFunctions SummableRealFunctionUP
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP PartialFunctionBasic
  MeasureLebesgueSet RealMetricBackground CenteredBallRelations
  CompactSummableFieldSealed CompactSummableFieldLaws CompactSummableMultivectors
  CompactSummableMultivectorAmbient CompactSummableMultivectorDensity
  CompactSummableMultivectorSupport CompactSummableCurrentZeroExtension
  CompactSummableAmbientFieldRepresentative CompactSummableFullCurrentAction
  CurrentLipschitzLebesgueActionDensity LipschitzUP FlatCurrentsUP
  MapSliceDefinition MapSliceTopAction MapSliceBallForm
  SliceTopLebesguePoints SliceTopOpenInclusion SliceTopComposition SliceTopIdentity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTopDirac.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation XI := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation hIncl := (fun (x : X) (_ : U x) => Logic.I).
Local Notation res d := (@current_open_restriction R h2 n d U Full hU hFull hIncl).
Local Notation W := (@compact_summable_multivector_space R h2 n n U hU).
Local Notation V := (exterior_power X n).
Local Notation NV := (@current_vector_mass R h2 n n).
Local Notation hNV := (@current_vector_mass_real_norm R h2 n n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation WA := (@CompactSummableField.space R XT V NV hNV Leb hLeb).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 n n U hU).
Local Notation qF := (@compact_summable_multivector_ambient_value R h2 n n Full hFull).
Local Notation fv := (@compact_summable_field_value R XT V NV hNV Leb hLeb).
Local Notation Omega := (map_slice_volume_form h2 n).
Local Notation Dirac := (@dirac_current R h2 n U hU).
Local Notation T xi := (@compact_summable_multivector_current R h2 n n U hU xi).
Local Notation hT xi := (@current_lipschitz_lebesgue_action_density_flat R h2 n n U hU xi).
Local Notation Ident := (fun x : X => x).
Local Notation hId dom := (@slice_top_inclusion_lipschitz R n dom).
Local Notation Slice f hf xi y :=
  (@map_slice R h2 n n 0 U hU f hf (T xi) (hT xi) y).

(** Source for [slice_top_density_coefficient]: the scalar r in
    Federer 4.3.3, p. 440. The standard volume covector reads the
    unique scalar coefficient of the original top-degree density,
    by the dual coordinate products of 4.1.6, pp. 351–352. *)
Definition slice_top_density_coefficient (xi : W) (x : X) : R :=
  pairing (raw xi x) Omega.

Local Notation q := slice_top_density_coefficient.
Local Notation LP xi := (measure_lebesgue_set Leb
  (@centered_closed_ball_relation R [the metricType R of XI])
  (partial_function_total (fun x : XI => (q xi x : real_line_metric R)))).

(** Source for [slice_top_ambient_field]: supporting compact
    ambient representation of the original summable density of
    Federer 4.3.3, p. 440, by zero extension as in 4.1.18. *)
Local Lemma slice_top_ambient_field (xi : W) :
  exists zeta : @compact_summable_multivector_space R h2 n n Full hFull,
    exists f : WA,
      (fv f = raw xi) /\
      @compact_summable_multivector_value R h2 n n Full hFull zeta =
        (fun x : current_domain R n Full => raw xi (set_val x)).
Proof.
have [zeta [hz _]] := compact_summable_multivector_ambient_representative xi.
have [f [hf _]] := compact_summable_ambient_field_representative zeta.
exists zeta, f; split=> //.
rewrite hf; apply: funext=> x.
pose x0 := @euclidean_full_domain_point R n x.
change (qF zeta (set_val x0) = raw xi (set_val x0)).
by rewrite compact_summable_multivector_ambient_inside hz.
Qed.

(** Source for [federer_4_3_3_inclusion_at]: existence and the first formula of
    Federer 4.3.3, p. 440, at every Lebesgue point of the original
    scalar top-degree density, by the defining limits of 4.3.1. *)
Theorem federer_4_3_3_inclusion_at (xi : W) (y : XI) :
  LP xi y ->
  @is_map_slice_at R h2 n n 0 U hU Ident (hId U) (T xi) (hT xi) y
    (q xi y *: Dirac y).
Proof.
move=> hy.
have [zeta [f [hf hz]]] := slice_top_ambient_field xi.
pose P := @compact_summable_multivector_current R h2 n n Full hFull zeta.
have hP := @current_lipschitz_lebesgue_action_density_flat
  R h2 n n Full hFull zeta.
have hDensity : @is_current_density_action R h2 n n Leb (fv f) P.
  have hRaw : qF zeta = raw xi.
    apply: funext=> x.
    pose x0 := @euclidean_full_domain_point R n x.
    change (qF zeta (set_val x0) = raw xi (set_val x0)).
    by rewrite compact_summable_multivector_ambient_inside hz.
  rewrite hf -hRaw; exact: compact_summable_full_current_action.
have hRes : T xi = res n P :=
  @compact_summable_current_zero_extension R h2 n n U hU xi zeta hz.
have hRF : @is_flat_current R h2 n n U hU (res n P) by rewrite -hRes; exact: (hT xi).
have [K [hK [hKU hOff]]] := compact_summable_multivector_ambient_carrier xi.
pose KF := @Build_smooth_compact_set R X N hN Full K (fun _ _ => Logic.I) hK.
have hKOff (x : current_domain R n Full) : ~ K (set_val x) ->
    @compact_summable_multivector_value R h2 n n Full hFull zeta x = 0.
  by rewrite hz; exact: hOff.
have hBound := @compact_summable_multivector_current_support
  R h2 n n Full hFull zeta KF hKOff.
have hSupp x : @current_support R h2 n Full hFull n P x -> U x.
  by move=> hx; apply: hKU; exact: hBound.
have hy' : measure_lebesgue_set Leb (@centered_closed_ball_relation
    R [the metricType R of XI])
    (partial_function_total (fun x : XI =>
      (pairing (fv f x) Omega : real_line_metric R))) y.
  rewrite hf; exact hy.
have hAt := @slice_top_identity_at R h2 n (hId Full) P hP f y hDensity hy'.
rewrite hf in hAt.
have hAtU := @slice_top_inclusion_restrict R h2 n U hU (hId Full) (hId U)
  P (q xi y *: @full_dirac_current R h2 n y) y hP hRF hSupp hAt.
have hPoint : res 0 (q xi y *: @full_dirac_current R h2 n y) =
    q xi y *: Dirac y.
  change (hom_as_linear (res 0) (q xi y *: @full_dirac_current R h2 n y) =
    q xi y *: hom_as_linear (res 0) (@full_dirac_current R h2 n y)).
  by rewrite linearZ.
rewrite hPoint in hAtU.
move: hRF hAtU; rewrite -hRes=> hRF hAtU.
rewrite (Prop_irrelevance hRF (hT xi)) in hAtU.
exact hAtU.
Qed.

(** Source for [federer_4_3_3_inclusion]: the first formula of
    Federer 4.3.3, p. 440, for the selected slice of 4.3.1. *)
Corollary federer_4_3_3_inclusion (xi : W) (y : XI) :
  LP xi y -> Slice Ident (hId U) xi y = q xi y *: Dirac y.
Proof.
move=> hy; exact: (map_slice_at_eq (@federer_4_3_3_inclusion_at xi y hy)).
Qed.

(** Source for [slice_top_inclusion_almost]: the first formula of
    4.3.3, p. 440, holds almost everywhere by the full-measure
    Lebesgue set of 2.9.9, pp. 156–157. This supplies the input to
    4.3.2(6), p. 438. *)
Local Lemma slice_top_inclusion_almost (xi : W) :
  measure_almost_everywhere Leb
    [set x | Slice Ident (hId U) xi x = q xi x *: Dirac x].
Proof.
have [zeta [f [hf _]]] := slice_top_ambient_field xi.
have hqMeas : is_measure_measurable_function Leb
    (partial_function_total (fun x : XI => (q xi x : real_line_metric R))).
  have h := @map_slice_density_coordinates_measurable R h2 n f Omega.
  have hFun : (fun x : XT => (@MultivectorDual.evaluation R X n
      (fv f x) Omega : real_line_metric R)) = (fun x : XI => (q xi x : real_line_metric R)).
    by apply: funext=> x; rewrite MultivectorDual.laws /q hf.
  rewrite -hFun; exact h.
have hConst : is_map_slice_bounded_baire_form h2 (fun _ : X => Omega).
  split.
    apply: continuous_baire_function=> x; exact: cst_continuous.
  exists 1; split; first exact: ler01.
  by move=> x; exact: map_slice_volume_form_comass h2 n.
have [a [ha _]] := @map_slice_density_pairing_integral R h2 n f
  (fun _ : X => Omega) 1 hConst.1 ler01
  (fun _ => map_slice_volume_form_comass h2 n).
have hq : is_measure_summable Leb (real_total_integrand (q xi)).
  exists a; rewrite hf in ha; exact ha.
apply: (measure_almost_everywhere_mono hLeb _
  (@slice_top_lebesgue_points R n (q xi) hqMeas hq)).
move=> x hx; exact: (@federer_4_3_3_inclusion xi x hx).
Qed.

(** Source for [federer_4_3_3]: the second formula of Federer 4.3.3,
    p. 440. The signed point-current sum runs over the fibre of g,
    with only finitely many nonzero terms, for almost every target. *)
Theorem federer_4_3_3 (xi : W) (g : X -> X)
    (hg : @is_locally_metric_lipschitz R XT XT setT g)
    (hgU : @is_locally_metric_lipschitz R XT XT U g) :
  measure_almost_everywhere Leb
    [set y | exists (F : {fset X}) (D : X -> Hom X X),
      [/\ forall x, x \in F -> g x = y,
       forall x, g x = y -> has_norm_differential N N Full g x (D x),
       forall x, g x = y -> x \notin F ->
         (Num.sg (@euclidean_det R n (hom_as_linear (D x))) * q xi x) *: Dirac x = 0 &
       Slice g hgU xi y =
         \sum_(x <- F)
           (Num.sg (@euclidean_det R n (hom_as_linear (D x))) * q xi x) *: Dirac x]].
Proof.
exact: (@slice_top_composition_of_identity R h2 n U hU
  (T xi) (hT xi) (q xi) g hg hgU (slice_top_inclusion_almost xi)).
Qed.
End SliceTopDirac.
