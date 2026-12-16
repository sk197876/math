(** Kolasiński, Lemmas 9.17, 9.19 and 9.24. Move the
    energy and defect estimates to the stationary open restriction
    used in the proof, with unchanged fibres and excess. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology cardinality ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts Hom Bilinear
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanHomOperator EuclideanHomCompositionBound
  EuclideanLebesgueDimensions EuclideanJacobianMeasurable EuclideanRectangularAdjoint HausdorffMeasure
  Distributions LipschitzUP LipschitzBasic CoveringFamilyUP MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureSubsetIntegral MeasureRestriction MeasureSupport MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasurableGraphEquivalence
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeLowerIntegral
  PartialZeroExtension ZeroExtensionNonnegative PartialExtendedOrderLoci
  ExtendedRealOrderTopology MetricClosedBalls MetricSubsetBackground
  RestrictedFunctionMeasurability PartialFunctionUP PartialFunctionBasic CountingMeasure NonnegativeSum SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds
  AllardFirstVariationFunctional AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement
  AllardLocalVarifoldOpenRestriction.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement.
From Menne2012 Require Import Approximation315Function MultiplePointAverage.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry AreaIntegrand EllipticOperators Ellipticity
  NegativeNorms DecayCanonicalSheetFluxGeometry DecayActualLipschitzGradient DecayGoodFibreRestriction
  DecayDefectCanonicalSheets DecayGradientErrorsAtScales DecayExcess DecayDefectLocalCut
  DecayHeightSheetDefect DecayHeightCutTilt Section8HoleRegions.

From MK2 Require Import DecayDefectFromComparisonScales DecaySheetAtScaleGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHeightDefectCut.
Variables (R : realType) (k l Q : nat).
Local Notation J := [the countType of ((nat * nat * nat)%type : Type)].
Local Notation m := k.+1.
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation H := (Hom (E m) (E l)).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation W0 := (inner_metric_space HP).
Local Notation NH := (inner_norm HP).
Local Notation NHnorm := (inner_norm_real_norm HP).
Local Notation B0 := (S_m H R^o 2).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation op := (@symmetric_operator_norm R H R^o NH NHnorm.1 abs 2).
Local Notation Lap := (@mk2_6_5_laplacian_form R m l).
Local Notation area := (@mk2_7_2_area_integrand R m l).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation HK := (@hausdorff_measure R (X n) m).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Variables (W : set (X n)) (V : set (Loc W) -> \bar R).
Variables (A : set (X n)).
Local Notation weight := (local_varifold_weight V).
Local Notation X0 := (mk2_8_2_X weight p A Q).
Local Notation f := (@menne_3_15_f R m l weight p q A Q).
Local Notation G := (A `&` (fun z : X n => (p z : X m)) @^-1` X0).
Variables (s r0 epsilon delta eta Lambda xi C1 L eps : R).
Local Notation rho j := ((2:R)^+j*s).
Local Notation C2 := ((2:R)^+(9 * m+3)%N * m%:R*Q%:R+8 * m%:R*C1).
Local Notation U := (@metric_open_ball R (X m) (0:X m) (64*s)).
Local Notation cut := (@mk2_closed_cylinder R n m T (0:X n) (64*s) (delta*(64*s)) `&`
  [set z : X n | N m (p z) < 64*s]).
Local Notation omitted := (measure_restrict weight (~` G) cut).
Local Notation mu := (measure_restrict Leb U).
Local Notation scale := (s^+m*xi^+2).
Variables (hU : forall x, U x -> norm_domain_interior (N m) U x).
Local Notation DD := (@distribution_space R (E m) (E l) (N m) (N l) (GN m) (GN l) U hU).
Local Notation L_act := (@mk2_6_2_L_action R m l U hU U).
Local Notation neg_norm := (@mk2_6_6_negative_norm R m l U hU 0 +oo).
Variables (dPhi dG : H -> Hom H R^o) (Hess : H -> B0) (g : X m -> X l).
Variables (v : R -> X m -> X l) (D_v : R -> X m -> W0) (P : R -> X m -> GA).
Local Notation Dv := (D_v (rho 10)).
Local Notation Dg := (@mk2_9_19_total_lipschitz_gradient R m l g).
Local Notation field K D := (is_measure_measurable_function (measure_restrict Leb K) (partial_function_total (fun x => (D x : W0)))).
Local Notation W0r r := (@metric_open_ball R (X m) (0:X m) (4*r)).
Local Notation projection P := (set_val (P : GA) : Hom (E n) (E n)).
Local Notation C r := (@mk2_closed_cylinder R n m T (0:X n) r r).
Local Notation tilt r := (fun z : GB => @euclidean_operator_norm R n n (projection z.2-projection (P r (p z.1)))).
Local Notation psi r := (fine (@mk2_9_8_psi R m l W T (0:X n) (r/2) V p (W0r r) (P r))).
Local Notation O := (@metric_open_ball R (X n) (0:X n) (4*r0)).
Local Notation Va := (@allard_local_to_ambient R n m O (@allard_local_open_restrict R n m W O V)).
Local Notation nu := (varifold_weight Va).

Theorem mk2_9_24_energy_and_defect_of_local_cut :
  (0 < Q)%N -> 0 < r0 -> mk2_8_2_projections T p q -> 0 < (2:R)^+18*s < r0 ->
  0 <= epsilon <= 1/8 -> epsilon <= 2*delta -> delta <= 1 ->
  open W -> is_local_integral_varifold V -> O `<=` W -> (weight O < +oo)%E ->
  @allard_local_total_first_variation R n m W V W=0%E ->
  A `<=` menne_cylinder T (0:X n) r0 r0%:E -> mk2_8_2_f_requirement weight p q A f ->
  (forall z, measure_support weight z -> N n z < 4*r0 -> N l (q z) <= epsilon*N n z/4) ->
  measure_measurable Leb U -> (Leb U < +oo)%E -> measure_measurable Leb X0 ->
  (Leb (U `\` X0)+omitted <= (C1*scale)%:E)%E -> 0 <= C1 -> 0 <= L ->
  0 <= Lambda <= 1/2 -> Lambda <= eta/(Num.sqrt m%:R) ->
  (forall x, X0 x -> g x=menne_multiple_point_average (f x)) -> is_metric_lipschitz_bound setT g 1 ->
  L_act dG Dv 0 ->
  0 <= eps < 1 -> dG 0=0 -> (forall z, (op (Hess z-Lap)%R <= eps%:E)%E) ->
  (forall z z', (op (Hess z-Hess z')%R <= (L*NH (z-z'))%:E)%E) ->
  (forall z, exists D' : H -> Hom H R^o,
    (forall w, has_norm_differential NH abs setT (fun w' => dG w' z) w (D' w)) /\
    forall w u', D' w u'=elliptic_form_value (Hess w) u' z) ->
  (forall w, has_norm_differential NH abs setT area w (dPhi w)) -> (forall w, NH w <= eta -> dPhi w=dG w) ->
  X0 0 -> f 0=menne_repeated_point Q (0:X l) ->
  (forall x y, X0 x -> X0 y -> menne_matching_distance (f x) (f y) <= Lambda*mdist x y) ->
  (forall r, r=rho 7 \/ r=rho 10 ->
    [ /\ (forall x, W0r r x -> has_norm_differential (N m) (N l) (W0r r) (v r) x (D_v r x)),
      (forall x, U x -> euclidean_operator_norm (D_v r x) <= 1/2),
      (forall x z, U x -> projection (P r x) z=z <-> range (j+hom_comp i (D_v r x)) z),
      field U (D_v r) & continuous (tilt r : GB -> R^o) /\
        (forall z, 0 <= tilt r z <= 1) /\ psi r <= xi ]) ->
  exists energy,
    is_elliptic_gradient_square U (fun x => Dg x-D_v (rho 7) x) energy /\
    energy <= C2*s^+m*xi^+2 /\
    forall Sg : DD, L_act dG Dg Sg -> ((s^-m)%:E * neg_norm Sg <= ((C2*L+7 * m%:R*C1)*xi^+2)%:E)%E.
Proof.
move=> Q0 r00 frame radius tolerance margin delta1 open_W integral_V O_W finite_cut stationary admissible fits cone
  measured_U finite_U measured_X0 bad C10 L0 small Lambda_eta average lip_g homogeneous eps_range origin
  close lip derivative exact_area agreement centre f0 lip_f comparison.
have s0 : 0 < s.
  have power0 : 0 < (2:R)^+18 by rewrite exprn_gt0 ?ltr0n.
  by move: (andP radius).1; rewrite -{1}(mulr0 ((2:R)^+18)) ltr_pM2l.
have scale_cap j : (j <= 18)%N -> rho j < r0.
  move=> ord.
  exact: (le_lt_trans (@ler_wpM2r R s (ltW s0) _ _ (ler_weXn2l (ler1n R 2) ord)) (andP radius).2).
have width : (64:R)*s= rho 6 by rewrite -natrX.
have cylinder_ambient t : 0 < t -> t <= r0 -> C t `<=` O.
  move=> t0 tr z inside.
  have at_ball := @mk2_8_2_s_cylinder_in_ball R n m T 1 t (lexx _) (ltW t0) z (ltac:(by rewrite mul1r)).
  apply: le_lt_trans at_ball _.
  have lower := @ler_wpM2l R 2 (ler0n R 2) _ _ tr.
  apply: le_lt_trans lower _.
  by rewrite ltr_pM2r ?ltr_nat.
have cut_O : cut `<=` O.
  move=> z [on_cyl _]; apply: (@cylinder_ambient (64*s)).
  - by rewrite mulr_gt0 ?ltr0n.
  - by rewrite width; exact: ltW (@scale_cap 6%N (isT : (6 <= 18)%N)).
  have [parallel ortho] := on_cyl.
  split=> //.
  have size := @ler_wpM2r R (64*s) (mulr_ge0 (ler0n R 64) (ltW s0)) _ _ delta1.
  rewrite mul1r in size.
  exact: le_trans ortho size.
have [rect_V finite_V stationary_a support_a [weight_on missed]] :=
  @mk2_9_19_finite_open_defect_cut R n m W V r0 cut G integral_V O_W finite_cut cut_O stationary.
have open_O := @metric_open_ball_open R (X n) (0:X n) (4*r0).
have A_O : A `<=` O.
  have compare : menne_cylinder T (0:X n) r0 r0%:E=C r0.
    by apply/seteqP; split=> z; rewrite /menne_cylinder /mk2_closed_cylinder /mkset lee_fin
      (linB (hom_eval_linear _)) hom_of_linearE.
  rewrite compare in admissible.
  exact: subset_trans admissible (@cylinder_ambient r0 r00 (lexx _)).
have weight_back S (S_O : S `<=` O) := esym (weight_on S S_O).
have [base_same fits_same] := @mk2_9_19_good_base_weight_agreement R m l Q O A weight nu p q f open_O A_O weight_back.
have fibre_same := @mk2_9_19_canonical_fibre_weight_agreement R m l Q O A weight nu p q open_O A_O weight_back.
have stationary_small : is_stationary_in Va (@metric_open_ball R (X n) (0:X n) r0).
  apply: (@measure_null_subset R (X n) (total_first_variation Va) (total_first_variation_is_measure rect_V.1) _ O _ stationary_a).
  move=> z near; apply: lt_le_trans near _.
  by rewrite -[r0 in r0 <= _]mul1r ler_pM2r ?ler1n.
have new_cone z : measure_support nu z -> N n z < 4*r0 -> N l (q z) <= epsilon*N n z/4.
  by move=> z_nu; exact: cone z (support_a z z_nu).1.
have new_bad : (Leb (U `\` mk2_8_2_X nu p A Q)+
    measure_restrict nu (~` (A `&` (fun z : X n => (p z : X m)) @^-1` mk2_8_2_X nu p A Q)) cut <= (C1*scale)%:E)%E.
  by rewrite -base_same missed.
have new_comparison r (choose_r : r=rho 7 \/ r=rho 10) :
    [ /\ (forall x, W0r r x -> has_norm_differential (N m) (N l) (W0r r) (v r) x (D_v r x)),
      (forall x, U x -> euclidean_operator_norm (D_v r x) <= 1/2),
      (forall x z, U x -> projection (P r x) z=z <-> range (j+hom_comp i (D_v r x)) z),
      field U (D_v r) & continuous (tilt r : GB -> R^o) /\
        (forall z, 0 <= tilt r z <= 1) /\
        fine (@mk2_9_8_normalised_excess R (r/2) m
          (measure_subset_upper_integral Va (pi @^-1` C (r/2)) (real_total_integrand (fun z : GB => (tilt r z)^+2)))) <= xi ].
  have [actual slope fixed measured [cont [range_t cap]]] := comparison r choose_r.
  have rpos : 0 < r by have [->|->] := choose_r; rewrite mulr_gt0 ?exprn_gt0 ?ltr0n.
  have rsmall : r < r0.
    have [->|->] := choose_r.
    - exact: (@scale_cap 7%N (isT : (7 <= 18)%N)).
    - exact: (@scale_cap 10%N (isT : (10 <= 18)%N)).
  have half_pos : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
  have half_small : r/2 <= r.
    rewrite ler_pdivrMr ?ltr0n //.
    by rewrite -[r in r <= _]mulr1 ler_pM2l ?ler1n.
  have head : C (r/2) `<=` O := @cylinder_ambient (r/2) half_pos (le_trans half_small (ltW rsmall)).
  have base z : C (r/2) z -> W0r r (p z).
    move=> [parallel _].
    have norm_p := (mk2_8_2_projections_norms frame z).1.
    have projected : N m (p z) <= r/2 by move: parallel; rewrite subr0 norm_p.
    have wider : r < 4*r by rewrite -[r in r < _]mul1r ltr_pM2r ?ltr1n.
    rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
    exact: (le_lt_trans (le_trans projected half_small) wider).
  have transfer := @mk2_9_24_cut_comparison_tilt R m l W O V T p (r/2) (W0r r) (P r)
    integral_V.1 open_O O_W head base.
  constructor=> //; split=> //; split=> //.
  by rewrite -transfer.
have [energy [squared [bound defect]]] :=
  @mk2_9_24_canonical_energy_and_defect R k l Q T p q Va A s r0 epsilon delta eta Lambda xi C1 L eps hU dPhi dG Hess g
  v D_v P Q0 r00 frame radius tolerance margin delta1 rect_V finite_V stationary_small admissible
  (ltac:(by rewrite -fibre_same; exact: fits_same.1 fits)) new_cone measured_U finite_U
  (ltac:(by rewrite -base_same)) new_bad C10 L0 small Lambda_eta (ltac:(by rewrite -base_same -fibre_same))
  lip_g homogeneous eps_range origin close lip derivative exact_area agreement
  (ltac:(by rewrite -base_same)) (ltac:(by rewrite -fibre_same))
  (ltac:(by rewrite -base_same -fibre_same)) new_comparison.
by exists energy.
Qed.

End DecayHeightDefectCut.
