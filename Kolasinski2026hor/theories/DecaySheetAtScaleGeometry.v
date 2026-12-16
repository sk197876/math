(** Kolasiński, Lemmas 9.15, 9.17 and 9.18. Choose the
    canonical sheets, then use full-density bases so that the
    exact chart Jacobians and tangents are available on every sheet. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions Hom
  InnerMetric HilbertFormCompactness InnerNorm EuclideanRectangularAdjoint NormDifferentialUP
  CurrentMapDifferential EuclideanJacobianMeasurable HausdorffMeasure MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureRestriction PartialFunctionUP MeasureAlmostUP MeasureAlmostBasic CountingMeasure NonnegativeSum CoveringFamilyUP LipschitzUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement.
From Menne2012 Require Import Approximation315Function.
From MK2 Require Import Section8LemmaSetting DecaySheetCarrier DecaySheetAtScale DecaySheetCount
  DecaySheetCanonicalCarrier DecaySheetComparison DecaySheetChartGeometry AreaIntegrand.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetAtScaleGeometry.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation J := [the countType of ((nat * nat * nat)%type : Type)].
Local Notation pi := (@grassmann_bundle_point R n k).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variable A : set (X n).
Local Notation X0 := (mk2_8_2_X mu p A Q).
Local Notation f := (@menne_3_15_f R k l mu p q A Q).
Local Notation good := (A `&` (fun z : X n => (p z : X k)) @^-1` X0).
Local Notation Du u := (@current_map_differential R k l setT u).

Theorem mk2_9_18_geometry_of_canonical_sheets (r Lip : R) (h : \bar R) :
  0 < r -> 0 <= Lip -> (0 < Q)%N -> mk2_8_2_projections T p q -> is_rectifiable_varifold V ->
  A `<=` menne_cylinder T (0:X n) r h -> mk2_8_2_f_requirement mu p q A f ->
  measure_measurable Leb X0 -> is_metric_lipschitz_bound X0 f Lip ->
  exists (B D : J -> set (X k)) (u : J -> X k -> X l) (S : J -> X k -> GA),
    let chart a := (fun x : X k => (j x+i (u a x):X n)) in
    let F a := chart a @` D a in
    let W U := nonnegative_sum setT (fun a => @set_varifold R n k (F a) U) in
    (forall a, measure_measurable Leb (B a) /\ D a `<=` B a /\ Leb (B a `\` D a)=0%E /\
      measure_measurable Leb (D a) /\ metric_set_bounded (D a)) /\
    (forall a, is_metric_lipschitz_bound setT (u a) Lip) /\
    (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) /\
    (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x=y] = (menne_multiplicity (f x) y)%:R%:E) /\
    (forall a x, D a x -> has_norm_differential (N k) (N l) setT (u a) x (Du (u a) x)) /\
    (forall a, F a `<=` good /\ is_metric_lipschitz setT (chart a) /\
      @is_locally_rectifiable_set R n k (F a) /\
      (forall x, D a x -> partial_function_graph (extended_euclidean_jacobian (chart a)) x
        (mk2_7_2_area_integrand (Du (u a) x))%:E) /\
      (forall x, D a x -> partial_function_graph (@approximate_tangent_plane R n k (measure_restrict H (F a)))
        (chart a x) (S a x) /\
        forall z, (set_val (S a x) : Hom (E n) (E n)) z=z <-> exists y, (j+hom_comp i (Du (u a) x)) y=z)) /\
    (forall U, (W U <= measure_restrict V (pi @^-1` (menne_cylinder T (0%R:X n) r h)) U)%E) /\
    measure_measurable mu good /\ varifold_weight W good=mu good.
Proof.
move=> r0 Lip0 Q0 frame rect_V contained fits measured_X0 lip_matching.
have [B [D [u [domains [differentiable [extensions [charts [counts _]]]]]]]] :=
  @mk2_9_15_varifold_of_canonical_sheets R k l Q V T p q A r Lip h r0 Lip0 Q0 frame rect_V
    contained fits measured_X0 lip_matching.
have actual a x : D a x -> has_norm_differential (N k) (N l) setT (u a) x (Du (u a) x).
  move=> Dx; have [L diff] := differentiable a x Dx.
  by rewrite (current_map_differential_unique diff).
have per_sheet a := @mk2_9_18_sheet_chart_geometry R k l T p q (D a) (u a) (Du (u a)) Lip
  frame (extensions a) (domains a).2.2.1 (domains a).2.2.2 (actual a).
have [D' select_plane] := choice per_sheet.
have [S core] := choice select_plane.
have LM := euclidean_lebesgue_is_measure R k.
have both a : D' a `<=` B a /\ Leb (B a `\` D' a)=0%E /\ metric_set_bounded (D' a) /\
    measure_measurable Leb (D' a).
  have [included [missing [measured [bounded _]]]] := core a.
  have [sub [null _]] := domains a.
  split; first exact: subset_trans included sub.
  split; last by split.
  have null_union := measure_null_union LM null missing.
  apply: (measure_null_subset LM _ null_union)=> x [Bx no].
  case: (pselect (D a x))=> Dx; [right|left]; by split.
have measurable_B a : measure_measurable Leb (B a).
  have equal : B a=D a `|` (B a `\` D a).
    apply/seteqP; split=> x.
    - move=> Bx; case: (pselect (D a x))=> Dx; [by left|by right; split].
    by move=> [Dx|[Bx _]]; first exact: (domains a).1 x Dx.
  rewrite {1}equal.
  exact: (measure_measurable_union LM (domains a).2.2.2 (measure_null_measurable LM (domains a).2.1)).
have same_weight := @mk2_9_15_sheet_comparison_on_good_fibres R k l Q J V T p q A B D' u (fun _ => Lip) r h
  frame Q0 rect_V contained fits both extensions charts counts.
exists B,D',u,S; cbn beta zeta.
split.
  move=> a; have [inside [null [bounded measured]]] := both a.
  by split; first exact: measurable_B; split=> //; split=> //; split.
split=> //; split=> //; split=> //; split.
  by move=> a x Dx; exact: actual a x ((core a).1 x Dx).
split; last exact same_weight.
move=> a; have [_ [_ [_ [_ [lips [rect [jacobian tangent]]]]]]] := core a.
split.
  move=> z [x Dx <-].
  have [Xx atom] := charts a x ((both a).1 x Dx).
  have canonical := @mk2_9_15_canonical_sheet_carrier R k l Q mu T p q A r h frame Q0 contained fits.
  have on_carrier : @mk2_9_15_sheet_carrier R k l Q p q X0 f (j x+i (u a x)).
    by exists x, (u a x); split=> //; split.
  have [Az [Xz _]] := (canonical _).1 on_carrier.
  by split.
split=> //; split=> //; split=> // x Dx.
have [at_x fixed] := tangent x Dx.
split=> // z; split.
- by move=> fixed_z; have [y _ Hy] := (fixed z).1 fixed_z; exists y.
by move=> [y Hy]; apply: (fixed z).2; exists y.
Qed.

End DecaySheetAtScaleGeometry.
