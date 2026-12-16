(** Kolasiński, Lemma 9.22. Apply the normalised inequality to
    the matching distance on the good base and the two comparison
    graphs, using the cylinder tilt for the matching differential. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanHomInnerCharts FiniteCoordinates InnerMetric InnerNorm CoveringFamilyUP MetricClosedBalls EuclideanRectangularAdjoint
  EuclideanHomOperator NormDifferentialUP EllipticInwardBalls LipschitzUP LipschitzBasic BorelFunctionUP RealMetricBackground
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureAlmostUP RestrictedAlmostEverywhere
  MeasureSubsetIntegral PartialFunctionBasic SummableRealFunctionUP CountingMeasure NonnegativeSum
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP RealPower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry DecayExcess DecayMatchingBaseBall DecayCoincidenceMeasurable
  DecayMatchingExtension DecayMatchingHeightData DecayMatchingActualDifferential DecayMatchingHeightLp DecayMatchingCylinderEnergy
  DecayInterpolationMenne DecayInterpolationHeightAtScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingInterpolationOnGraphs.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation mR := (m%:R:R).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation adjp := (euclidean_rectangular_adjoint p).
Local Notation adjq := (euclidean_rectangular_adjoint q).
Local Notation proj S := (set_val (S : GA) : Hom (E n) (E n)).
Variables (s eps lambda lambda0 Lambda : R) (V : set GB -> \bar R) (X0 W : set (X m)).
Variables (B D : J -> set (X m)) (u : J -> X m -> X l).
Variables (f : X m -> menne_multiple_point_space (X l) Q) (g v w diff : X m -> X l).
Variables (Dw Ddiff Dg : X m -> Hom (E m) (E l)) (M : X m -> GA).
Local Notation U := (@metric_open_ball R (X m) 0 s).
Local Notation U32 := (@metric_open_ball R (X m) 0 (32*s)).
Local Notation C := (@metric_closed_ball R (X m) 0 s).
Local Notation C2 := (@metric_closed_ball R (X m) 0 (2*s)).
Local Notation good := (C `&` X0).
Local Notation G2 := (C2 `&` X0).
Local Notation Y := (X0 `&` [set x | f x=menne_repeated_point Q (g x)]).
Local Notation A := (U `&` Y).
Local Notation mu := (measure_restrict Leb U).
Local Notation norm mu p := (finite_total_scalar_lp_norm mu (p:R)%:E).
Local Notation L mu p := (total_scalar_lp mu (p:R)%:E).
Local Notation h v x := (menne_matching_distance (f x) (menne_repeated_point Q (v x))).
Local Notation difference := (fun x : X m => N l (diff x)).
Local Notation error1 := (fun x : X m => N l (g x-v x)).
Local Notation error2 := (fun x : X m => N l (g x-w x)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m l)).
Local Notation energy := (norm (measure_restrict Leb U32) 2 (fun x => NH (Dg x-Dw x))).
Local Notation e1 := (norm mu 1 error1).
Local Notation e2 := (norm mu 1 error2).
Local Notation cylinder := (@mk2_closed_cylinder R n m T (0:X n) s s).
Local Notation graph a := (fun x : X m => (adjp x+adjq (u a x):X n)).
Local Notation sheets := (fun S : set GB => nonnegative_sum setT (fun a => @set_varifold R n m (graph a @` D a) S)).
Local Notation slope := (@euclidean_operator_norm R m l).
Local Notation tilt := (fun z : GB => @euclidean_operator_norm R n n (proj z.2-proj (M (p z.1)))).
Local Notation psi := (fine (@mk2_9_8_normalised_excess R s m
  (measure_subset_upper_integral V (pi @^-1` cylinder) (real_total_integrand (fun z => (tilt z)^+2))))).
Local Notation holes := (fine (Leb (C `\` X0))).

Theorem mk2_9_22_interpolation_on_comparison_graphs (Bu Cu : R) :
  (2 <= m)%N -> (0 < Q)%N -> 0 < s -> 0 < eps ->
  ((6:R)^+m+1)*eps <= lambda -> lambda <= lambda0 -> lambda0 <= omega/2 ->
  mk2_8_2_projections T p q -> is_rectifiable_varifold V -> 0 <= Lambda <= 1/2 -> Lambda <= (Q%:R)^-1 ->
  X0 0 -> f 0=menne_repeated_point Q (0:X l) -> measure_measurable Leb X0 ->
  (Leb (C `\` Y) <= (((6:R)^+m+1)*eps*s^+m)%:E)%E ->
  is_metric_lipschitz_bound X0 f Lambda -> is_metric_lipschitz_bound X0 g Lambda ->
  is_metric_lipschitz_bound C2 v Lambda -> is_metric_lipschitz_bound C2 w Lambda ->
  (forall a, measure_measurable Leb (B a) /\ D a `<=` B a /\ Leb (B a `\` D a)=0%E /\
    metric_set_bounded (D a) /\ measure_measurable Leb (D a)) ->
  (forall a, is_metric_lipschitz_bound setT (u a) Lambda) ->
  (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x=y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall S, (sheets S <= V S)%E) ->
  U `<=` W -> (forall x, W x -> has_norm_differential (N m) (N l) W w x (Dw x)) ->
  (forall x, U x -> slope (Dw x) <= 1/2 /\
    (forall z, proj (M x) z=z <-> range (adjp+hom_comp adjq (Dw x)) z)) ->
  continuous (tilt : GB -> R^o) -> (forall z, 0 <= tilt z <= 1) ->
  (forall x, C x -> diff x = v x-w x) -> 0 <= Bu -> 0 <= Cu -> (forall x, N l (diff x) <= Bu) ->
  (forall x y, U x -> U y -> N l (diff x-diff y) <= Cu*N m (x-y)) ->
  measure_almost_everywhere mu [set x : X m | has_norm_differential (N m) (N l) U diff x (Ddiff x)] ->
  L mu 1 error1 -> L mu 1 error2 -> L mu 2 (fun x => NH (Ddiff x)) ->
  L (measure_restrict Leb U32) 2 (fun x => NH (Dg x-Dw x)) ->
  norm mu 1 difference <= e1+e2 -> norm mu 2 (fun x => NH (Ddiff x)) <= 4*energy ->
  real_power s (-((mR+2)/2))*norm (measure_restrict Leb good) 2 (fun x => h v x) <=
    4*Q%:R*(@mk2_9_22_interpolation_constant R m)*
      (real_power lambda mR^-1*(real_power s (-(mR/2))*Num.sqrt holes+psi+real_power s (-(mR/2))*energy)+
       real_power lambda (-(1/2))*(real_power s (-mR-1)*(e1+e2))).
Proof.
move=> dim Q0 s0 eps0 min_lambda lambda_range lambda_cap frame rect_V small Lambda_Q centre f0 meas_X missing_y
  lip_f lip_g lip_v lip_w domains lips support count ordered UW smooth comparison tilt_cont tilt_small
  diff_value Bu0 Cu0 bounded lips_diff actual_diff L1 L2 LD energy_L means grad_diff.
have [meas_U [meas_C [UC [volume [mass0 [volume_C holes_eq]]]]]] := @mk2_9_22_base_ball_data R k s X0 s0.
have mass : mu setT=(omega*s^+m)%:E by rewrite /measure_restrict setIT volume.
have finite_U : (Leb U < +oo)%E by rewrite volume ltry.
have finite_C : (Leb C < +oo)%E by rewrite volume_C.
have meas_good := measure_measurable_intersection LM meas_C meas_X.
have finite_good : (Leb good < +oo)%E.
  apply: le_lt_trans _ finite_C; exact: (@measure_mono R (X m) Leb LM good C (fun x hx => hx.1)).
have lambda0_pos : 0 < lambda.
  have one_le : 1 <= (6:R)^+m+1 by rewrite lerDr exprn_ge0 ?ler0n.
  exact: lt_le_trans (mulr_gt0 (lt_le_trans ltr01 one_le) eps0) min_lambda.
have meas_Y := @mk2_9_22_coincidence_measurable R (X m) (X l) Q Leb X0 f g Lambda
  Q0 Lambda_Q LM (@euclidean_lebesgue_borel_regular R m) meas_X lip_f lip_g.
have meas_A := measure_measurable_intersection LM meas_U meas_Y.
have omitted_eq : U `\` A = U `\` Y.
  by apply/seteqP; split=> x [Ux other]; split=> //; [move=> Yx; apply: other; split|move=> [_ Yx]; exact: other].
have omitted : (Leb (U `\` A) <= (lambda*s^+m)%:E)%E.
  have [_ [_ [_ [_ [_ [_ equal]]]]]] := @mk2_9_22_base_ball_data R k s Y s0.
  rewrite omitted_eq equal; apply: le_trans missing_y _; rewrite lee_fin.
  have power0 : 0 <= s^+m := exprn_ge0 m (ltW s0).
  exact: (@ler_wpM2r R (s^+m) power0 _ _ min_lambda).
have holes0 : 0 <= holes := fine_ge0 (measure_nonnegative LM _).
have holes_finite : Leb (C `\` X0) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative LM _)); apply: le_lt_trans _ finite_C.
  exact: (@measure_mono R (X m) Leb LM (C `\` X0) C (fun x hx => hx.1)).
have holes_value : Leb (U `\` (good `&` U)) = holes%:E.
  have same : U `\` (good `&` U) = U `\` X0.
    apply/seteqP; split=> x [Ux other]; split=> //.
    - move=> Xx; exact: other (conj (conj (UC x Ux) Xx) Ux).
    by move=> [[_ Xx] _]; exact: other Xx.
  by rewrite same holes_eq fineK.
have GC2 : good `<=` C2.
  move=> x [Cx _]; apply: le_trans Cx _.
  have one_two : (1:R) <= 2 by rewrite ler1n.
  by have bound := @ler_wpM2r R s (ltW s0) _ _ one_two; rewrite mul1r in bound.
have good_G2 : good `<=` G2 by move=> x hx; split; [exact: GC2|exact: hx.2].
have U_good_G2 : U `&` X0 `<=` G2 by move=> x [Ux Xx]; exact: good_G2 x (conj (UC x Ux) Xx).
have A_G2 : A `<=` G2 by move=> x [Ux [Xx _]]; exact: U_good_G2 x (conj Ux Xx).
have G2_X : G2 `<=` X0 by move=> x [].
have G2_C : G2 `<=` C2 by move=> x [].
have good_X : good `<=` X0 by move=> x [].
have [K [BK [BK0 [bounded_K [lips_K [Kgood coincides]]]]]] :=
  @mk2_9_22_matching_height_data R m l Q G2 f g w s Lambda Q0 s0 Lambda_Q G2_C
    (metric_lipschitz_bound_restrict G2_X lip_f) (metric_lipschitz_bound_restrict G2_C lip_w).
have [DK [ordinary [measured_DK cap_DK]]] := @mk2_9_22_matching_actual_differential R m K 2 (ler0n R 2) lips_K.
have [psi0 [a [a0 [good_integral tilt_bound]]]] := @mk2_9_22_matching_gradient_cylinder_energy R k l Q J T p q
  s Lambda V X0 W B D u f w Dw M K DK frame Q0 rect_V s0 small centre f0 (fun x y Xx Xy => lip_f.2 x y Xx Xy)
  UW meas_U meas_X finite_U domains lips support count ordered smooth comparison
  (fun x hx => esym (Kgood x (U_good_G2 x hx))) ordinary measured_DK cap_DK tilt_cont tilt_small.
have Lheight := @mk2_9_22_matching_height_ltwo R m l Q good f v s Lambda Q0 s0 Lambda_Q GC2 meas_good finite_good
  (metric_lipschitz_bound_restrict good_X lip_f) (metric_lipschitz_bound_restrict GC2 lip_v).
have good_integral' : is_measure_subset_integral Leb (good `&` U)
    (real_total_integrand (fun x => (N m ([ffun e : 'I_m => DK x (@coordinate_basis R m e)] : X m))^+2)) a%:E.
  have same : good `&` U = U `&` X0.
    apply/seteqP; split=> x; first by move=> [[_ Xx] Ux]; split.
    by move=> [Ux Xx]; split=> //; split; first exact: UC x Ux.
  by rewrite same.
have on_U := @almost_everywhere_for_restricted_measure R (X m) Leb LM U _ ordinary.
have energy0 := function_seminorm_nonnegative
  (finite_total_scalar_lp_norm_laws (measure_restrict_is_measure LM U32) (2:R)%:E) energy_L.
have pointwise x : good x -> h v x <= `|K x|+Num.sqrt (Q%:R:R)*difference x.
  move=> good_x.
  have distance_change := @mk2_9_22_matching_height_change R (X m) (X l) Q f v w x.
  have direct := le_trans (ler_norm _) distance_change.
  have same : h w x = K x := esym (Kgood x (good_G2 x good_x)).
  rewrite same inner_metric_distanceE -(diff_value x good_x.1) in direct.
  have added := lerD direct (ler_norm (K x)).
  by rewrite subrK [Num.sqrt _*difference x + `|K x|]addrC in added.
have at_scale := @mk2_9_22_interpolation_height_at_scale R k l Q s lambda good A (fun x => h v x) K error1 error2 DK
  diff Ddiff (@elliptic_euclidean_ball_interior R m 0 s) (omega*s^+m) BK Bu Cu a holes psi energy
  dim Q0 s0 lambda0_pos (le_trans lambda_range lambda_cap) meas_U meas_good meas_A (fun x hx => hx.1)
  (fun x hx => hx.1) omitted mass0 mass BK0 bounded_K lips_K Lheight
  (fun x => mdist_ge0 (f x) (menne_repeated_point Q (v x))) pointwise
  L1 L2 (fun _ => inner_norm_nonnegative (IP l) _) (fun x Ax => coincides x (A_G2 x Ax) Ax.2.2)
  on_U Bu0 Cu0 bounded lips_diff actual_diff LD means grad_diff a0 holes0 psi0 energy0 holes_value good_integral' tilt_bound.
by rewrite [real_power s (-mR-1)*(e1+e2)]mulrDr.
Qed.

End DecayMatchingInterpolationOnGraphs.
