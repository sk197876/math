(** Menne (2010), proof of Lemma 3.15(7)(a)(b), p. 399.
    Apply the approximate affine formula and tangent identification
    to the same countable family of sheets. At an atom the affine
    tangent is the graph of any sheet through that atom. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricBiLipschitzUP LipschitzUP NormDifferentialUP ApproximateDifferentialUP
  MetricDensities CountingMeasure NonnegativeSum EuclideanLebesgueDimensions
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  TangentConeUP HausdorffMeasure LipschitzMeasurableImages MeasureSetDensity CenteredBallRelations.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardRectifiableVarifolds.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints
  LipschitzApproximateAffine AffineSheetTangent ApproximationStatement ApproximateAffineUniqueness.
From Menne2012 Require Import Approximation315ExtendedSheets Approximation315SheetDerivatives
  Approximation315SheetChart Approximation315ChartTangent.
From Menne2010 Require Import ActiveSheetCount.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SheetTangents.
Variables (R : realType) (n m Q : nat).
Local Notation IP := (@euclidean_inner_productP R (n.+1+m)).
Local Notation IF := (@euclidean_inner_productP R n.+1).
Local Notation IG := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (inner_metric_space IF).
Local Notation Z := (inner_metric_space IG).
Local Notation E := (R_n R (n.+1+m)).
Local Notation F := (R_n R n.+1).
Local Notation G := (R_n R m).
Local Notation GP := (projection_grassmann R (n.+1+m) n.+1).
Local Notation GB := (grassmann_bundle R (n.+1+m) n.+1).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation HK := (@hausdorff_measure R X n.+1).
Variables (U : set X) (V : set (@metric_subset R GB
  (@grassmann_bundle_point R (n.+1+m) n.+1 @^-1` U)) -> \bar R).
Local Notation mu := (local_varifold_weight V).
Local Notation tangent := (@approximate_tangent_plane R (n.+1+m) n.+1 mu).
Variables (p : Hom E F) (q : Hom E G) (j : Hom F E) (k : Hom G E).
Hypotheses (pj : forall y, p (j y) = y) (pk : forall z, p (k z) = 0)
  (qj : forall y, q (j y) = 0) (qk : forall z, q (k z) = z).
Hypotheses (j_norm : forall y, inner_norm IP (j y) = inner_norm IF y)
  (k_norm : forall z, inner_norm IP (k z) = inner_norm IG z).
Variables (A : set Y) (f : Y -> menne_multiple_point_space Z Q) (H : set X) (L : R).
Local Notation proj := (fun x : X => (p x : Y)).
Local Notation join y z := ((j y + k z)%R : X).
Hypothesis reconstruct : forall x : X, join (p x) (q x) = x.

(** Parts (7a) and (7b) with the graph and carrier conclusions
    of the preceding steps as hypotheses. *)
Theorem menne_3_15_7_ab_of_graph_with_base :
  open U -> is_local_integral_varifold V -> measure_measurable Leb A -> 0 <= L ->
  (forall y z, A y -> A z -> menne_matching_distance (f y) (f z) <= L * mdist y z) ->
  is_metric_lipschitz_bound setT proj 1 ->
  (forall x, H x -> A (p x) -> menne_qpoint_support (f (p x)) (q x : Z)) ->
  (forall y z, A y -> menne_qpoint_support (f y) z ->
    U (join y z) /\ (0 < upper_metric_density n.+1 mu (join y z))%E) ->
  measure_almost_everywhere_on Leb A [set y |
    exists (values : 'I_Q -> Z) (linear : 'I_Q -> Hom F G),
      let g := menne_affine_multiple_point values linear in
      [ /\ menne_approximate_affine_model A f y g, f y = g 0,
        (forall (w : 'I_Q -> Z) (D : 'I_Q -> Hom F G),
          (forall z, menne_affine_multiple_point w D z = g z) -> menne_equal_base_linear_parts w D) &
        forall x, H x -> p x = y -> exists S : GP,
          partial_function_graph tangent x S /\
          [set (p z, q z) | z in range (set_val S : Hom E E)] =
            norm_tangent_cone (@menne_join_norm R n.+1 m)
              (menne_qvalued_graph setT (fun z => g (z-y))) (y, q x)]].
Proof.
move=> open_U integral_V meas_A L0 lip_f lip_p graph carrier.
have [B [u [meas_B lip_u sheet count]]] := @menne_3_15_extended_sheets R n.+1 m Q A f L
  meas_A L0 lip_f.
pose I := [the countType of ((nat * nat * nat)%type : Type)].
have lip' (i : I) : is_metric_lipschitz setT (u i).
  exists (L+1); split; first by lra.
  split; first by lra.
  move=> a b _ _; apply: le_trans ((lip_u i).2 a b Logic.I Logic.I) _.
  by rewrite mulrDl mul1r lerDl mdist_ge0.
have choice_D (i : I) := @menne_3_15_ordinary_sheet_derivative R n m (B i) (u i)
  (meas_B i) (lip' i).
have [D ordinary] := choice choice_D.
pose chart (i : I) (y : Y) := join y (u i y).
pose derivative (i : I) y := j + hom_comp k (D i y).
pose plane i y := [set v : F * G | v.2 = D i y v.1].
have fit (i : I) y : B i y -> A y /\ menne_qpoint_support (f y) (u i y).
  exact: sheet.
have chart_image (i : I) : chart i @` B i `<=` U.
  by move=> x [y By <-]; have [Ay atom] := @fit i y By; exact: (carrier y _ Ay atom).1.
have chart_positive (i : I) x : (chart i @` B i) x -> (0 < upper_metric_density n.+1 mu x)%E.
  by move=> [y By <-]; have [Ay atom] := @fit i y By; exact: (carrier y _ Ay atom).2.
have chart_bilip (i : I) := @menne_3_15_sheet_chart_bilipschitz R n.+1 m p j k pj pk
  j_norm k_norm (u i) L (lip_u i) lip_p.
have chart_lip (i : I) : @is_metric_lipschitz R Y X setT (chart i).
  exists (2+L); split; first by lra.
  exact: (chart_bilip i).1.
have meas_chart (i : I) := euclidean_lipschitz_measurable_image (chart_lip i) (meas_B i).
have chart_inverse (i : I) y : p (chart i y) = y.
  by rewrite /chart linearD /= pj pk addr0.
have chart_differential (i : I) y (ord : has_norm_differential (inner_norm IF) (inner_norm IG)
    setT (u i) y (D i y)) := @menne_3_15_sheet_chart_differential R n.+1 m p q j k
      pj pk qj qk j_norm k_norm (u i) y (D i y) ord.
have by_sheet (i : I) : measure_almost_everywhere_on Leb (B i) [set y |
    exists S : GP, partial_function_graph tangent (chart i y) S /\
      [set (p z, q z) | z in range (set_val S : Hom E E)] = plane i y].
  have domain_bilip : is_metric_bilipschitz_bound (B i) (chart i) (2+L).
    have [[positive upper] lower] := chart_bilip i.
    split; first by split=> // a b _ _; exact: upper a b Logic.I Logic.I.
    by move=> a b _ _; exact: lower a b Logic.I Logic.I.
  have ord : measure_almost_everywhere_on Leb (B i) [set y |
      injective (derivative i y) /\
      has_norm_differential (inner_norm IF) (inner_norm IP) setT (chart i) y (derivative i y) /\
      partial_function_graph (measure_set_density Leb
        (@centered_closed_ball_relation R [the metricType R of Y]) (~` B i)) y 0%E].
    apply: (measure_null_subset (@euclidean_lebesgue_is_measure R n.+1) _ (ordinary i)).
    move=> y [By not_ord]; split=> //; move=> [density [hD _]].
    have [hChart inj_D _] := @chart_differential i y hD.
    by apply: not_ord.
  have one : 1 < 2+L by lra.
  have h := @menne_3_15_chart_tangent R n.+1 m U V (B i) (chart i) proj (2+L) (derivative i)
    open_U integral_V (meas_chart i) (chart_image i) (chart_positive i) domain_bilip one
    lip_p (fun y _ => chart_inverse i y) ord.
  have both := measure_almost_everywhere_and (@euclidean_lebesgue_is_measure R n.+1)
    ((measure_almost_everywhere_on_implication _ _ _).1 h)
    ((measure_almost_everywhere_on_implication _ _ _).1 (ordinary i)).
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (measure_almost_everywhere_mono (@euclidean_lebesgue_is_measure R n.+1) _ both)=> y [hy ho] By.
  have [S [S_at range_eq]] := hy By.
  have [_ [hD _]] := ho By.
  have [_ _ plane_eq] := @chart_differential i y hD.
  by exists S; split=> //; rewrite range_eq.
have count_on y : A y -> forall z,
    @counting_measure R I [set i | B i y /\ u i y = z] = (menne_multiplicity (f y) z)%:R%:E.
  by move=> Ay z; exact: count y z Ay.
have affine := @menne_2_5_2_of_sheets R n m Q A f I B u meas_A meas_B
  (fun i => ltac:(have [c [c0 [c0' lip]]] := lip' i;
    exists c; split=> //; split=> // a b _ _; exact: lip a b Logic.I Logic.I)) count_on.
pose P (i : I) := [set y | B i y ->
  (forall L', has_approximate_differential (inner_norm IG) (B i) (u i) y L' -> L' = D i y) /\
  exists S : GP, partial_function_graph tangent (chart i y) S /\
    [set (p z, q z) | z in range (set_val S : Hom E E)] = plane i y].
have all_sheets : measure_almost_everywhere Leb (\bigcap_(i : I) P i).
  apply: (measure_almost_everywhere_countable (@euclidean_lebesgue_is_measure R n.+1)); first exact: countableP.
  move=> i _.
  have both := measure_almost_everywhere_and (@euclidean_lebesgue_is_measure R n.+1)
    ((measure_almost_everywhere_on_implication _ _ _).1 (ordinary i))
    ((measure_almost_everywhere_on_implication _ _ _).1 (by_sheet i)).
  apply: (measure_almost_everywhere_mono (@euclidean_lebesgue_is_measure R n.+1) _ both).
  by move=> y [hD hS] By; split; [exact: (hD By).2.2 | exact: hS By].
have all := measure_almost_everywhere_and (@euclidean_lebesgue_is_measure R n.+1) all_sheets
  ((measure_almost_everywhere_on_implication _ _ _).1 affine).
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono (@euclidean_lebesgue_is_measure R n.+1) _ all)=> y [all_y af_y] Ay.
have [e [F_y [e_inj active derivatives [values' [D' [model' strong]]] model]]] := af_y Ay.
pose values i := u (e i) y.
have model_law : menne_approximate_affine_model A f y (menne_affine_multiple_point values F_y) := model.
have base_value : f y = menne_affine_multiple_point values F_y 0.
  have tupleE : [tuple (values i + F_y i 0 : Z) | i < Q] = [tuple values i | i < Q].
    by apply: eq_from_tnth=> i; rewrite !tnth_mktuple linear0 addr0.
  rewrite /menne_affine_multiple_point tupleE.
  apply: menne_qpoint_ext=> z.
  have fibres :
      [set i | B i y /\ u i y = z] = [set i | (e @` setT) i /\ u i y = z].
    change (([set i | B i y] `&` [set i | u i y = z]) =
      ((e @` setT) `&` [set i | u i y = z])).
    by rewrite active.
  have h := count_on y Ay z.
  rewrite fibres (menne_sheet_tuple_count (fun i => u i y) z e_inj) in h.
  change (menne_multiplicity (f y) z = menne_atom_count [tuple values i | i < Q] z).
  have real_count := EFin_inj h.
  by have /eqP := real_count; rewrite eqr_nat eq_sym=> /eqP.
have models_eq := menne_approximate_affine_model_unique model_law model'.
have strong_y w G' :
    (forall z, menne_affine_multiple_point w G' z = menne_affine_multiple_point values F_y z) ->
    menne_equal_base_linear_parts w G'.
  move=> same; apply: strong=> z.
  by rewrite same models_eq.
exists values, F_y; split=> //.
move=> x Hx p_x.
have support_x := graph x Hx (ltac:(by rewrite p_x) : A (p x)).
rewrite p_x in support_x.
have atom : exists i : I, B i y /\ u i y = q x.
  apply: contrapT=> no_sheet.
  have empty : [set i : I | B i y /\ u i y = q x] = set0.
    by apply/seteqP; split=> i hx; [exfalso; apply: no_sheet; exists i|].
  have h := count_on y Ay (q x).
  rewrite empty counting_measure_sum nonnegative_sum_empty in h.
  have atom_pos : (0 < menne_multiplicity (f y) (q x : Z))%N := support_x.
  have positive : (((0:R)%:E) < ((menne_multiplicity (f y) (q x : Z))%:R : R)%:E)%E.
    by rewrite lte_fin ltr0n.
  by move: positive; rewrite -h ltxx.
have [i [By value]] := atom.
have active_i : [set h | B h y] i := By.
rewrite active in active_i.
have [l _ e_l] := active_i.
subst i.
have [derivative_eq [S [S_on plane_eq]]] := all_y _ Logic.I By.
have F_eq := derivative_eq _ (derivatives l).
have value_eq : values l = q x := value.
have chart_eq : chart (e l) y = x.
  by rewrite /chart value -p_x reconstruct.
exists S; split; first by rewrite -chart_eq.
rewrite plane_eq /plane -F_eq -value_eq.
symmetry.
exact: (@menne_3_15_affine_sheet_tangent R n.+1 m Q values F_y y (strong_y values F_y (fun _ => erefl _)) l).
Qed.

Theorem menne_3_15_7_ab_of_graph :
  open U -> is_local_integral_varifold V -> measure_measurable Leb A -> 0 <= L ->
  (forall y z, A y -> A z -> menne_matching_distance (f y) (f z) <= L * mdist y z) ->
  is_metric_lipschitz_bound setT proj 1 ->
  (forall x, H x -> A (p x) -> menne_qpoint_support (f (p x)) (q x : Z)) ->
  (forall y z, A y -> menne_qpoint_support (f y) z ->
    U (join y z) /\ (0 < upper_metric_density n.+1 mu (join y z))%E) ->
  measure_almost_everywhere_on Leb A [set y |
    exists (values : 'I_Q -> Z) (linear : 'I_Q -> Hom F G),
      let g := menne_affine_multiple_point values linear in
      [ /\ menne_approximate_affine_model A f y g,
        (forall (w : 'I_Q -> Z) (D : 'I_Q -> Hom F G),
          (forall z, menne_affine_multiple_point w D z = g z) -> menne_equal_base_linear_parts w D) &
        forall x, H x -> p x = y -> exists S : GP,
          partial_function_graph tangent x S /\
          [set (p z, q z) | z in range (set_val S : Hom E E)] =
            norm_tangent_cone (@menne_join_norm R n.+1 m)
              (menne_qvalued_graph setT (fun z => g (z-y))) (y, q x)]].
Proof.
move=> open_U integral_V meas_A L0 lip_f lip_p graph carrier.
have almost := @menne_3_15_7_ab_of_graph_with_base open_U integral_V meas_A L0 lip_f lip_p graph carrier.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono (@euclidean_lebesgue_is_measure R n.+1) _
  ((measure_almost_everywhere_on_implication _ _ _).1 almost)).
move=> y at_y inside.
have [v [D [model _ strong tangent_law]]] := at_y inside.
by exists v,D; split.
Qed.

End SheetTangents.
