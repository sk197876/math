(** Menne (2012), Lemma 7.8, p. 42.
    The whole-space summable representatives used in the contraction
    and smoothing argument admit compact Lipschitz approximants. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses SeparableTargetNormedMeasurability NormClassOneUP NormDifferentialUP NormRegularity
  NormRegularityLocal NormOpenDomainLaws NormClassZeroTopology NormCompactFunctionBound
  NormLocalLipschitzScalarProduct EuclideanLocalLipschitzCompactSupport
  EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanLebesgueBoxes EuclideanLebesgueCompactInner EuclideanDistributionMeasureContext
  EuclideanOpenDomainMeasure CurrentDomain IsotropyGroupTopology
  Distributions SmoothCompactSet SmoothTestSpaces SmoothFunctionSupport
  SmoothTestLoneDensity RadonCompactScalarIntegral VectorLoneApproximation
  VectorDaniellPairingMeasurability SeparableVectorLone TotalNormedLone
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  TopologicalBorel MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP MeasurableFunctionUP PartialFunctionPreimages
  MeasureLpMembershipUP MeasureLpAlmostEquality MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP CountablyMeasurableUP MeasurePushforward RadonImageLpPullback InjectivePushforwardIntegral.
From Menne2012 Require Import AdjointContractionLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LoneDensity.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation Full := (setT : set X).
Local Notation hFull := (fun x : X => fun _ : Full x => norm_full_domain_interior NX x).
Local Notation FT := (@current_domain R m Full).
Local Notation mu := (@euclidean_open_domain_measure R m Full).
Local Notation hfM := (@euclidean_open_domain_measure_laws R m Full hFull).1.
Local Notation hfR := (@euclidean_open_domain_measure_laws R m Full hFull).2.
Local Notation s := (set_val : FT -> T).
Variables (V : lmodType R) (NV : V -> R).
Hypothesis GV : is_real_norm NV.
Local Notation VT := (real_norm_metric_space GV).
Local Notation Meas f := (is_measure_measurable_function Leb (partial_function_total (f : X -> VT))).
Local Notation E := (@distribution_smooth_space R X V NX NV GX GV Full hFull).
Local Notation ev := (@distribution_smooth_value R X V NX NV GX GV Full hFull).
Local Notation hE := (@distribution_smooth_laws R X V NX NV GX GV Full hFull).
Local Notation DT := (@distribution_test_space R X V NX NV GX GV Full hFull).
Local Notation tv := (@distribution_test_value R X V NX NV GX GV Full hFull).
Variable a : X.

Lemma menne_7_8_smooth_test_compact_lipschitz (theta : DT) :
  @menne_adjoint_compact_lipschitz_field R m V NV GV a (tv theta).
Proof.
have [K hK] := smooth_test_support_bound hE theta.
pose C := smooth_compact_carrier K.
have hC : @compact XT C := smooth_compact_is_compact K.
have hOff : forall x, ~ C x -> tv theta x = 0.
  move=> x hx.
  have h := (smooth_function_compact_support_iff hE K (smooth_test_inclusion hE theta)).1 hK.
  exact (h x hx).
have hClass j := smooth_test_value_smooth hE theta j.
have hLoc := @norm_class_one_locally_metric_lipschitz R X V NX NV GX GV Full (tv theta) ((norm_class_firstP GX GV Full (tv theta)).1 (hClass 1%N)).
have [L [hL hLip]] := @euclidean_local_lipschitz_compact_support_global R m V NV GV
  (tv theta) C hC hOff hLoc.
have hZero := (norm_class_zeroP GX GV Full (tv theta)).1 (hClass 0%N).
have hCont : continuous (fun y : T => (tv theta y : VT)).
  move=> x; apply: (continuous_comp (@euclidean_distribution_inner_to_norm R m x)).
  exact: (@norm_class_zero_continuous_at R X V NX NV GX GV Full (tv theta) x hZero Logic.I).
split.
  constructor.
  - rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hm.
  move=> V0 hV0; rewrite partial_function_total_preimage.
  exact: (@euclidean_borel_measurable R m _ (open_borel_set ((@continuousP T VT (fun y => (tv theta y : VT))).1 hCont V0 hV0))).
have [M [hM hSup]] := @norm_class_zero_compact_bounded R X V NX NV GX GV Full C (tv theta)
  hC (fun _ _ => Logic.I) hZero.
have hId : norm_class_zero NX NX Full (fun x : X => x).
  move=> x _; split; first exact: norm_full_domain_interior.
  move=> e he; exists e; split=> // y _ hy.
  by rewrite [x+y]addrC addrK.
have [r [hr hR]] := @norm_class_zero_compact_bounded R X X NX NX GX GX Full C (fun x=>x)
  hC (fun _ _ => Logic.I) hId.
exists (r+NX a), L, M; split.
  have hLe : r <= r+NX a by rewrite lerDl inner_norm_nonnegative.
  exact: lt_le_trans hr hLe.
split; first exact: ltW hL.
split; first exact: ltW hM.
split; first exact: hLip.
split.
- move=> x; case: (pselect (C x))=> hx; first exact: hSup.
  by rewrite hOff // (real_seminorm_zero GV.1) ltW.
move=> x hx; apply: hOff=> hIn.
have hB := inner_norm_triangle hX x (-a).
rewrite inner_normN in hB.
have hUp := le_trans hB (lerD (hR x hIn) (lexx _)).
by rewrite (lt_geF hx) in hUp.
Qed.

Theorem menne_7_8_compact_lipschitz_lone_dense (f : X -> V) b :
  is_complete_metric_space VT -> is_separable_normed_space GV -> Meas f ->
  is_measure_integral Leb (real_total_integrand (fun x => NV (f x))) b%:E ->
  is_vector_lone_approximable NV Leb (@menne_adjoint_compact_lipschitz_field R m V NV GV a) f.
Proof.
move=> hComplete hSep hF hInt e he.
have [D [hCount hDense]] := hSep.
have hMeas := @separable_target_measurable_normed R X V NV GV D Leb hm
  (partial_function_total (f : X -> VT)) hCount hDense hF.
have hL := @total_normed_lone_from_norm_integral R X V NV GV Leb hm f b hMeas hInt.
have hPush : measure_pushforward s mu = Leb.
  rewrite euclidean_open_domain_measure_ambient; by apply: funext=> A; rewrite /measure_restrict setTI.
have hs : continuous s.
  move=> x.
  exact: (@continuous_comp FT XT T (@set_val XT Full) (fun y : XT => (y : T)) x
    (@set_type_val_continuous XT Full x) (@euclidean_distribution_norm_to_inner R m (s x))).
have hRad : is_radon_measure (measure_pushforward s mu) by rewrite hPush; exact: euclidean_lebesgue_radon.
have hCA : measure_countably_measurable (measure_pushforward s mu) setT.
  by rewrite hPush; exact: euclidean_lebesgue_countably_measurable.
have hLP : is_measure_lp_function (measure_pushforward s mu) 1 (partial_function_total (f : X -> VT))
  by rewrite hPush.
have [hPull _] := @radon_image_lp_pullback R FT T V NV GV mu hfM hfR s hs hRad
  D hCount hDense hCA 1 (partial_function_total (f : X -> VT)) hLP.
have hAlmost : measure_almost_equal mu (partial_function_precompose s (partial_function_total (f : X -> VT)))
    (partial_function_total (fun x : FT => (f (s x) : VT))).
  apply: (@measure_almost_everywhere_mono R FT mu hfM setT _ _ (measure_almost_everywhere_true hfM))=> x _.
  by exists (f (s x)); split; first apply/partial_function_precompose_total.
have hPull' := @measure_lp_function_almost_equal R FT V NV GV mu hfM 1 _ _ hPull hAlmost.
have [theta [d [hd hde]]] := @smooth_test_lone_total_dense R m V NV GV hComplete hSep
  Full hFull E ev hE mu hfM hfR (@radon_positive_compact_integral R FT mu hfM hfR)
  (@radon_positive_compact_integral_laws R FT mu hfM hfR) (fun x : FT => f (s x)) hPull' e he.
exists (tv theta),d; split; first exact: menne_7_8_smooth_test_compact_lipschitz.
split=> //.
rewrite -hPush.
apply: (@injective_pushforward_integral_iff R FT T mu hfM s
  (real_total_integrand (fun x => NV (f x-tv theta x))) _ d%:E).1.
  by move=> x y; apply: val_inj.
apply: (measure_integral_graph_equivalent _ hd)=> x z.
change (partial_function_graph (real_total_integrand (fun y : FT => NV (f (s y)-tv theta (s y)))) x z <->
    partial_function_graph (real_total_integrand (fun y : T => NV (f y-tv theta y))) (s x) z).
by rewrite !real_total_integrand_graph.
Qed.
End LoneDensity.
