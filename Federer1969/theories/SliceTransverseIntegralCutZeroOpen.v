(** Federer (1969), 4.3.11, p. 449, with zero target
    dimension on an open domain. Carry the compact germ to
    the ambient space for the scalar cuts, then restrict the
    resulting integral current back to the original domain. *)
From mathcomp Require Import all_boot all_order all_algebra ssrint
  boolp classical_sets functions reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormRegularity NormClassOneUP NormClassZeroTopology NormClassHigherRestriction
  NormClassOneCompactLipschitz ScalarNormExtendedEmbedding RealMetricBackground
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  CompactSupportFunctionUP SmoothCompactSet LipschitzUP McShaneExtensionTheorem
  CompactLipschitzRetractEnlargement CurrentSpaces CurrentSupportGeometry
  CurrentOpenRestriction CurrentIntegrationCriterion CurrentProperSupportRestriction
  CurrentOpenIdentitySmooth CurrentFlatLipschitzPushforwardSealed CurrentLipschitzCompactImage
  FlatChainLocalisationTransfer FlatCurrentFinite
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentUnionInclusions
  IntegralCurrentMonotone IntegralCurrentAlgebra CurrentDegreeTransport CurrentDegreeTransportIdentity
  MapSliceDefinition SliceTimeDegreeTransport SliceEmptyTarget VitaliNonmeasurableSet
  SliceIntegralOpenClasses SliceTransverseInclusion SliceTransverseClassOneScalarExtension
  SliceTransverseWeight SliceTransverseWeightAlgebra SliceTransverseWeightImage
  SliceTransverseIntegralCutZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EmptyTargetOpen.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation X j := (R_n R j).
Local Notation NX j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hNX j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation XT j := (real_norm_metric_space (hNX j)).
Local Notation LR := (real_line_metric R).
Local Notation A := (fun t:R^o=>`|t|).
Local Notation hA := (@scalar_absolute_value_norm R).
Local Notation Full := (@setT (X N)).
Local Notation hFull := (fun (x:X N) (_:True)=>@norm_full_domain_interior R (X N) (NX N) x).
Variable U : set (XT N).
Hypothesis hU : forall x,U x -> norm_domain_interior (NX N) U x.
Local Notation hUF := (fun (x:X N) (_:U x)=>Logic.I).
Local Notation C := (@current_space R h2 N U hU m).
Local Notation CF := (@current_space R h2 N Full hFull m).
Local Notation Int := (@is_integral_current R h2 N U hU m).
Local Notation Flat := (@is_flat_current R h2 N m U hU).
Local Notation spt := (@current_support R h2 N U hU m).
Local Notation sptF := (@current_support R h2 N Full hFull m).
Local Notation sA := (@real_function_support R (XT N)).
Local Notation hI := (@slice_transverse_identity_local R N U hU).
Local Notation Inc := (@CurrentFlatLipschitzPushforward.value R h2 N N m U Full
  hU hFull (fun x:X N=>x) hUF hI).
Local Notation Res := (@current_open_restriction R h2 N m U Full hU hFull hUF).
Variable T : C.
Hypothesis hTI : Int T.
Local Notation hNT := (@integral_current_is_normal R h2 N m U hU T hTI).
Local Notation hRep := hNT.1.1.
Variable alpha : X N -> R.
Hypothesis hAlpha : norm_class_one (NX N) A U alpha.
Hypothesis hInteger : forall x, sA alpha x -> spt T x -> @real_integers R (alpha x).
(** Source for [empty_target_weight_class_zero]: supporting step for the
    original class-one scalar weight in Federer 4.3.11, p. 448, for the empty
    target on an open domain. *)
Local Lemma empty_target_weight_class_zero : norm_class_zero (NX N) A U alpha.
Proof. by have [D hD] := hAlpha; exact: norm_class_one_zero hD. Qed.
Local Notation hAlpha0 := empty_target_weight_class_zero.
Local Notation Wt a ha := (@slice_transverse_weight R h2 N m U hU T hRep a ha).

(** Source for [slice_transverse_open_whole_integer_weight]:
    the integer-weight case of the fibre statement in
    Federer 4.3.11, p. 449, when the fibre is the whole
    source. The compact inclusion is that of 4.1.14,
    pp. 370–372. *)
Theorem slice_transverse_open_whole_integer_weight : Int (Wt alpha hAlpha0).
Proof.
have [K0 hTK0] := hTI.
have [K [hI0 hK]] := @compact_lipschitz_retract_enlargement R N U hU K0.
have hSub : smooth_compact_carrier K0 `<=` smooth_compact_carrier K.
  move=> x hx; exact (@norm_domain_interior_member R (X N) (NX N) (hNX N)
    (smooth_compact_carrier K) x (@hI0 x hx)).
have hTK := @integral_current_compact_monotone R h2 N U hU K0 K hSub m T hTK0.
have hTS := (@integral_current_normal_supported R h2 N U hU K m T hTK).2.
have hTKF := @supported_normal_current_is_flat R h2 N m U hU K T (conj hNT hTS).
pose hTF := (ex_intro _ K hTKF : Flat T).
pose Q := Inc T hTF.
pose KF := @current_compact_index_in_open R N U Full K (fun _ _ => Logic.I).
have hKF := @slice_integral_ambient_retract R N U hU K hK.
have eI : @flat_chain_localisation_identity_lipschitz R N U hU = hI := Prop_irrelevance _ _.
have hQI := @slice_integral_open_push_integral R h2 N U hU K m T hTF hTK.
rewrite eI in hQI.
pose hQN := (@integral_current_normal_supported R h2 N Full hFull KF m Q hQI).1.
pose hQ := hQN.1.1.
have [_ eS] := @slice_transverse_compact_inclusion_exact R h2 N U hU m T hTF.
have [beta [W [hW [hKW [hWU [hBeta1 eBeta]]]]]] :=
  @slice_transverse_compact_class_one_scalar_extension R N U hU K alpha hAlpha.
have [D hD] := hBeta1.
have hBeta := norm_class_one_zero hD.
have hBetaU := @norm_class_zero_open_restriction R (X N) R^o (NX N) A
  Full U beta (subsetT _) hU hBeta.
have hBetaC : continuous (fun x : XT N => (beta x : LR)).
  move=> x.
  exact (@continuous_comp (XT N) (real_norm_metric_space hA) LR
    (fun y=>beta y) (fun t=>t) x
    (@norm_class_zero_continuous_at R (X N) R^o (NX N) A (hNX N) hA Full beta x hBeta Logic.I)
    (@scalar_norm_real_identity_continuous R (beta x))).
have [L hL] := @norm_class_one_compact_lipschitz R (X N) R^o (NX N) A (hNX N) hA
  Full (smooth_compact_carrier KF) beta hBeta1 (subsetT _) (smooth_compact_is_compact KF).
have hBetaL : @is_metric_lipschitz R (XT N) LR (smooth_compact_carrier KF) beta.
  exists L; split; first exact hL.1.
  split; first exact hL.2.1.
  move=> x y hx hy; have h := hL.2.2 x y hx hy.
  rewrite real_norm_metric_distanceE in h.
  by rewrite real_line_metric_distanceE.
have [u [hUL [huEq _]]] :=
  @federer_2_10_44_scalar R (XT N) (smooth_compact_carrier KF) beta hBetaL.
have hUQ x : sptF Q x -> u x=beta x by rewrite eS=> hx; exact: (@huEq x (@hTS x hx)).
have hIntQ x : sptF Q x -> @real_integers R (beta x).
  rewrite eS=> hx; rewrite (@eBeta x (@hKW x (@hTS x hx))).
  case: (pselect (sA alpha x))=> ha; first exact: (@hInteger x ha hx).
  by rewrite (@real_function_zero_off_support R (XT N) alpha x ha); exists 0%Z.
pose Qw := @slice_transverse_weight R h2 N m Full hFull Q hQ beta hBeta.
have hQw := @slice_transverse_whole_integer_weight R h2 N KF hKF u hUL
  m Q hQ hQI beta hBeta hBetaC hUQ hIntQ.
pose P := Wt beta hBetaU.
pose hPF := (ex_intro _ K (@slice_transverse_weight_flat R h2 N m U hU T hRep
  beta hBetaU K hTKF) : Flat P).
have eP : P = Wt alpha hAlpha0.
  apply: (@slice_transverse_weight_agrees_on_support R h2 N m U hU T hRep beta alpha hBetaU hAlpha0).
  by move=> x hx; exact: (@eBeta x (@hKW x (@hTS x hx))).
have hClassId := (@norm_class_firstP R (X N) (X N) (NX N) (NX N) (hNX N) (hNX N) U (fun x:X N=>x)).1
  (@current_open_identity_smooth R N U hU 1%N).
have eW := @slice_transverse_weight_image R h2 N N m U Full hU hFull
  (fun x:X N=>x) hUF hI hClassId K T hRep hTKF beta hBeta hBetaU hQ.
change (Inc P hPF=Qw) in eW.
have eQw : Res Qw = Wt alpha hAlpha0.
  rewrite -eW.
  exact: (etrans (@slice_transverse_compact_inclusion_exact R h2 N U hU m P hPF).1 eP).
rewrite -eQw; exists K.
exact: (@slice_integral_open_restrict_integral R h2 N U hU K m Qw hQw).
Qed.

(** Source for [federer_4_3_11_transverse_integral_empty_target_open]:
    the integral-valued case of Federer 4.3.11, p. 449,
    for the empty target. The slice ball quotients are
    constant by 4.3.1, p. 437. *)
Theorem federer_4_3_11_transverse_integral_empty_target_open
    (f : X N -> X 0) (hf : @is_locally_metric_lipschitz R (XT N) (XT 0) U f) (z : X 0) :
  let P := Wt alpha hAlpha0 in
  let Q := @current_degree_transport R h2 N U hU m (m+0) (esym (addn0 m)) P in
  exists hQ : @is_flat_current R h2 N (m+0) U hU Q,
    @is_map_slice_at R h2 N 0 m U hU f hf Q hQ z P /\ Int P.
Proof.
move=> P Q.
have hPI : Int P := slice_transverse_open_whole_integer_weight.
have hF := (rectifiable_current_is_flat_finite_mass (integral_current_is_rectifiable hPI)).1.
have [K hK] := hF.
pose hQ := (ex_intro _ K (@slice_time_flat_transport_supported R h2 N U hU m (m+0)
  (esym (addn0 m)) K P hK) : @is_flat_current R h2 N (m+0) U hU Q).
exists hQ; split; last exact hPI.
have hAt := @slice_empty_target_at R h2 N m U hU f hf Q hQ z.
exact: (eq_ind _ (fun S=>@is_map_slice_at R h2 N 0 m U hU f hf Q hQ z S) hAt P
  (@current_degree_transport_roundtrip R h2 N U hU m (m+0) (esym (addn0 m)) (addn0 m) P)).
Qed.
End EmptyTargetOpen.
