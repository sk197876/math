(** Kolasiński, Lemma 9.17, equation (decay:gradient-errors).
    Use the two comparison scales on the same base ball.
    The larger scale also bounds the restricted sheet energies. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology normedtype num_normedtype pseudometric_normed_Zmodule normed_module ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm EuclideanHomOperator EuclideanRectangularAdjoint EuclideanLebesgueDimensions EllipticSystemForms
  EuclideanJacobianMeasurable HausdorffMeasure CoveringFamilyUP NormDifferentialUP LipschitzUP BorelFunctionUP BorelFunctionBasic
  RealMetricBackground MetricClosedBalls MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP MeasurableFunctionUP RestrictedFunctionMeasurability
  CountingMeasure NonnegativeSum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From Menne2012 Require Import MultiplePointAverage.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry AreaIntegrand DecayExcess DecayActualLipschitzGradient DecaySheetCarrier
  DecayGradientCarrierComparison DecayComparisonTiltIntegral DecayCanonicalGoodBaseEnergy
  DecayComparisonEnergyAcrossHoles DecayRestrictedSheetEnergies DecayGradientErrorsAssembly.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGradientErrorsAtScales.
Variables (R : realType) (k l Q : nat).
Local Notation m := k.+1.
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation W0 := (inner_metric_space HP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation HK := (@hausdorff_measure R (X n) m).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation J := [the countType of ((nat * nat * nat)%type : Type)].
Local Notation MP := (menne_multiple_point_space (X l) Q).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation proj S := (set_val (S : GA) : Hom (E n) (E n)).
Variables (V : set GB -> \bar R) (X0 : set (X m)) (f : X m -> MP) (g : X m -> X l).
Variables (B D : J -> set (X m)) (u : J -> X m -> X l) (S : J -> X m -> GA).
Variables (v : R -> X m -> X l) (Dv : R -> X m -> W0) (P : R -> X m -> GA).
Variables (s Lip C1 xi : R).
Local Notation scale a := ((2:R)^+a*s).
Local Notation U := (@metric_open_ball R (X m) (0:X m) (scale 6)).
Local Notation W r := (@metric_open_ball R (X m) (0:X m) (4*r)).
Local Notation A a := (U `&` D a).
Local Notation Dg := (@mk2_9_19_total_lipschitz_gradient R m l g).
Local Notation Du a := (@mk2_9_19_total_lipschitz_gradient R m l (u a)).
Local Notation w a := (fun x : X m => (j x+i (u a x):X n)).
Local Notation F a := (w a @` D a).
Local Notation whole := (fun K : set GB => nonnegative_sum setT (fun a => @set_varifold R n m (F a) K)).
Local Notation tilt r := (fun z : GB => @euclidean_operator_norm R n n (proj z.2-proj (P r (p z.1)))).
Local Notation square r := (fun z : GB => (tilt r z)^+2).
Local Notation slope := (@euclidean_operator_norm R m l).
Local Notation C r := (@mk2_closed_cylinder R n m T (0:X n) r r).
Local Notation cut r := (measure_restrict V (pi @^-1` (C (r/2)))).
Local Notation psi r := (fine (@mk2_9_8_normalised_excess R (r/2) m
  (measure_subset_upper_integral V (pi @^-1` C (r/2)) (real_total_integrand (square r))))).
Local Notation error := (s^+m*xi^+2).
Local Notation factor := ((2:R)^+(9 * m+3)%N * m%:R*Q%:R+8 * m%:R*C1).
Local Notation measured K D := (is_measure_measurable_function (measure_restrict Leb K) (partial_function_total D)).

Theorem mk2_9_17_gradient_errors_at_comparison_scales :
  mk2_8_2_projections T p q -> (0 < Q)%N -> is_rectifiable_varifold V -> 0 < s ->
  0 <= Lip <= 1/2 -> X0 0 -> f 0=menne_repeated_point Q (0:X l) ->
  (forall x y, X0 x -> X0 y -> menne_matching_distance (f x) (f y) <= Lip*mdist x y) ->
  is_metric_lipschitz_bound setT g 1 -> (forall x, X0 x -> g x=menne_multiple_point_average (f x)) ->
  measure_measurable Leb U -> measure_measurable Leb X0 -> (Leb U < +oo)%E ->
  (Leb (U `\` X0) <= (C1*error)%:E)%E ->
  (forall a, measure_measurable Leb (B a) /\ D a `<=` B a /\ Leb (B a `\` D a)=0%E /\
    metric_set_bounded (D a) /\ measure_measurable Leb (D a)) ->
  (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x=y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall a, is_metric_lipschitz_bound setT (u a) Lip) ->
  (forall a x, D a x -> partial_function_graph (extended_euclidean_jacobian (w a)) x
    (@mk2_7_2_area_integrand R m l (Du a x))%:E) ->
  (forall a x, D a x -> partial_function_graph (@approximate_tangent_plane R n m (measure_restrict HK (F a)))
    (w a x) (S a x)) ->
  (forall a x z, D a x -> proj (S a x) z=z <-> range (j+hom_comp i (Du a x)) z) ->
  (forall K, (whole K <= V K)%E) ->
  (forall r, r=scale 7 \/ r=scale 10 ->
    [ /\ (forall x, W r x -> has_norm_differential (N m) (N l) (W r) (v r) x (Dv r x)),
      (forall x, U x -> slope (Dv r x) <= 1/2),
      (forall x z, U x -> proj (P r x) z=z <-> range (j+hom_comp i (Dv r x)) z),
      measured U (Dv r) & continuous (tilt r : GB -> R^o) /\ (forall z, 0 <= tilt r z <= 1) /\ psi r <= xi ]) ->
  exists a7 a10 (e : J -> R) total,
    [ /\ is_elliptic_gradient_square U (fun x => Dg x-Dv (scale 7) x) a7,
      is_elliptic_gradient_square U (fun x => Dg x-Dv (scale 10) x) a10,
      (forall a, 0 <= e a /\ is_elliptic_gradient_square (A a) (fun x => Du a x-Dv (scale 10) x) (e a)),
      nonnegative_sum setT (fun a => (e a)%:E)=total%:E &
      0 <= a7 /\ a7+a10+total <= factor*error ].
Proof.
move=> frame Q0 rect_V s0 small centre f0 lip_f lip_g average measured_U measured_X0 finite_U bad domains support
  counts lips jacobian tangent fixed ordered comparison.
have half1 : (1/2:R) <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
have [Lip0 Lip_half] := andP small.
have small_Lip : 0 <= Lip <= 1 by apply/andP; split; last exact: le_trans Lip_half half1.
have lips_half a : is_metric_lipschitz_bound setT (u a) (1/2).
  split; first by rewrite divr_ge0 ?ler0n.
  move=> x y _ _; exact: le_trans ((lips a).2 x y Logic.I Logic.I) (ler_wpM2r (mdist_ge0 x y) Lip_half).
have open_U := @metric_open_ball_open R (X m) (0:X m) (scale 6).
have mass0 := measure_nonnegative LM (U `\` X0).
have mass_fin : Leb (U `\` X0) \is a fin_num.
  by rewrite (ge0_fin_numE mass0); exact: le_lt_trans bad (ltry _).
pose mass := fine (Leb (U `\` X0)).
have mass_eq : Leb (U `\` X0)=mass%:E := esym (fineK mass_fin).
have mass_le : mass <= C1*error by move: bad; rewrite mass_eq lee_fin.
have scale_pos a : 0 < scale a by rewrite mulr_gt0 ?exprn_gt0 ?ltr0n.
have half_scale a : scale a.+1/2 = scale a.
  by rewrite (exprS (2:R) a) (mulrC (2:R) ((2:R)^+a))
    -(mulrA ((2:R)^+a) 2 s) (mulrC (2:R) s) (mulrA ((2:R)^+a) s 2) mulfK ?pnatr_eq0.
have half7 := half_scale 6%N.
have half10 := half_scale 9%N.
have r_le : scale 6 <= scale 9.
  exact: (@ler_wpM2r R s (ltW s0) _ _ (ler_weXn2l (ler1n R 2) (isT : (6 <= 9)%N))).
have one_scale r : r=scale 7 \/ r=scale 10 -> 0 < r /\ scale 6 <= r/2.
  by move=> [->|->]; split; try exact: scale_pos; rewrite ?half7 ?half10.
have one_cylinder r : r=scale 7 \/ r=scale 10 ->
    let C0 := @mk2_9_15_sheet_carrier R m l Q p q (U `&` X0) f in
    is_metric_lipschitz_bound setT (fun z : X n => (p z : X m)) 1 /\
    @is_locally_rectifiable_set R n m C0 /\
    (forall K, (@set_varifold R n m C0 K <= cut r K)%E) /\
    (forall K, (nonnegative_sum setT (fun a => @set_varifold R n m (w a @` A a) K) <= cut r K)%E).
  move=> r_choice C0.
  exact: (@mk2_9_17_gradient_carrier_comparison R m l Q J T p q V X0 f B D u Lip (scale 6) (r/2)
    frame rect_V small_Lip (scale_pos 6) (one_scale r r_choice).2 centre f0 lip_f
    (fun a => (domains a).2) lips support counts ordered measured_U measured_X0).
have squared_cont r : continuous (tilt r : GB -> R^o) -> continuous (square r : GB -> R^o).
  move=> actual z.
  have same : (square r : GB -> R^o)=(fun z : GB => tilt r z*tilt r z) by apply: funext=> y; rewrite expr2.
  by rewrite same; exact: cvgM (actual z) (actual z).
have one_integral r (r_choice : r=scale 7 \/ r=scale 10) :
    is_varifold (cut r) /\ (cut r setT < +oo)%E /\ 0 <= psi r /\
    is_measure_integral (cut r) (real_total_integrand (square r)) (((r/2)^+m)* (psi r)^+2)%:E.
  have [_ _ _ _ [cont [_ _]]] := comparison r r_choice.
  have pos : 0 < r/2 by rewrite divr_gt0 ?ltr0n //; exact: (one_scale r r_choice).1.
  exact: (@mk2_9_17_comparison_tilt_cylinder_integral R m n T V (r/2) (square r)
    pos rect_V.1 (squared_cont _ cont) (fun _ => sqr_ge0 _)).
have one_energy r (r_choice : r=scale 7 \/ r=scale 10) :
    exists a, 0 <= a /\ is_elliptic_gradient_square U (fun x => Dg x-Dv r x) a /\
    a <= 2 * m%:R*Q%:R*((r/2)^+m)*(psi r)^+2+4 * m%:R*C1*error.
  have [smooth slope_v fixed_v measured_v [cont [tilt_range _]]] := comparison r r_choice.
  have [p_lips [rect [dominated _]]] := one_cylinder r r_choice.
  have [varifold [finite [_ integral]]] := one_integral r r_choice.
  have U_W : U `<=` W r.
    move=> x height; apply: lt_le_trans height _.
    have above := one_scale r r_choice.
    apply: le_trans above.2 _.
    have r0 := ltW above.1.
    have half_le : r/2 <= r.
      rewrite ler_pdivrMr ?ltr0n //.
      by have h := @ler_wpM2l R r r0 1 2 (ler1n R 2); rewrite mulr1 in h.
    have one_le_four := @ler_wpM2r R r r0 1 4 (ler1n R 4).
    by apply: le_trans half_le _; rewrite mul1r in one_le_four.
  have tilt_cap z : square r z <= 1.
    by have h := @lerXn2r R 2 _ _ (andP (tilt_range z)).1 ler01 (andP (tilt_range z)).2; rewrite expr1n in h.
  have [b [_ [value one]]] := @mk2_9_17_canonical_good_base_energy R k l Q J T p q U X0 (W r) B u
    f g (v r) (Dv r) (P r) (cut r) 1 (((r/2)^+m)*(psi r)^+2)
    frame Q0 U_W measured_U measured_X0 finite_U (fun a => (domains a).1) support counts lips_half smooth
    (fun x Ux => conj (slope_v x Ux) (fun z => fixed_v x z Ux)) average lip_g measured_v
    p_lips rect varifold finite dominated cont ler01 tilt_cap integral.
  have [a [a0 [energy complement]]] := @mk2_9_17_comparison_energy_on_ball R m l U X0 g (Dv r) b mass
    (ltn0Sn k) measured_U measured_X0 finite_U mass_eq lip_g measured_v
    (fun x Ux => le_trans (slope_v x Ux) half1) value.
  exists a; split; first exact a0.
  split; first exact energy.
  have coeff : (0:R) <= 4 * m%:R by rewrite mulr_ge0 ?ler0n.
  apply: le_trans complement _.
  rewrite -!(mulrA (2 * m%:R*Q%:R)) -(mulrA (4 * m%:R) C1 error).
  exact: lerD one (ler_wpM2l coeff mass_le).
have r7 : scale 7=scale 7 \/ scale 7=scale 10 := or_introl erefl.
have r10 : scale 10=scale 7 \/ scale 10=scale 10 := or_intror erefl.
have [a7 [a70 [energy7 bound7]]] := one_energy _ r7.
have [a10 [_ [energy10 bound10]]] := one_energy _ r10.
have [_ [_ [psi70 _]]] := one_integral _ r7.
have [is10 [finite10 [psi100 integral10]]] := one_integral _ r10.
have [_ [_ [_ dom10]]] := one_cylinder _ r10.
have [_ slope10 fixed10 measured10 [cont10 [range10 psi10_xi]]] := comparison _ r10.
have [_ _ _ _ [_ [_ psi7_xi]]] := comparison _ r7.
have sheet_measured a : measured (A a) (fun x => (Du a x:W0)).
  have [actual _] := @mk2_9_19_lipschitz_gradient_data R m l (u a) Lip (lips a).
  exact: (@measurable_function_for_restricted_measure R (X m) W0 Leb LM (A a) _ actual).
have sheet_slope a x : D a x -> slope (Du a x) <= 1/2.
  by move=> _; have [_ [_ [_ h]]] := @mk2_9_19_lipschitz_gradient_data R m l (u a) Lip (lips a);
    exact: le_trans (h x) Lip_half.
have tilt_cap z : square (scale 10) z <= 1.
  by have h := @lerXn2r R 2 _ _ (andP (range10 z)).1 ler01 (andP (range10 z)).2; rewrite expr1n in h.
have [e [total [energy_sheets [sum_eq bound_sheets]]]] :=
  @mk2_9_17_restricted_sheet_energies R m l T p q U D u (fun a x => Du a x) S (P (scale 10)) (Dv (scale 10))
    (cut (scale 10)) Lip 1 (((scale 10/2)^+m)*(psi (scale 10))^+2)
    frame open_U measured_U finite_U
    (fun a => conj (domains a).2.2.2.1 (conj (domains a).2.2.2.2 (lips a)))
    jacobian tangent fixed fixed10 sheet_slope slope10 sheet_measured measured10
    (continuous_borel_function (squared_cont _ cont10)) tilt_cap ler01 (varifold_measure is10) finite10 dom10 integral10.
rewrite {1}half7 in bound7.
rewrite {1}half10 in bound10.
rewrite {1}half10 in bound_sheets.
rewrite mulrA in bound_sheets.
have final_bound := @mk2_9_17_gradient_errors_sum R m Q s C1 xi (psi (scale 7)) (psi (scale 10)) a7 a10 total
  Q0 s0 (ltac:(by apply/andP; split)) (ltac:(by apply/andP; split)) bound7 bound10 bound_sheets.
by exists a7,a10,e,total; constructor; last split.
Qed.

End DecayGradientErrorsAtScales.
