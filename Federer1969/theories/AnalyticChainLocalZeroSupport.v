(** Federer (1969), 4.2.28, pp. 433–434. The analytic
    hull in degree zero isolates each actual support point.
    Local scalar multiplication reduces its germ to the
    original flat point-support theorem. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  NormBoundedLinearTopology FiniteCoordinates FiniteDualDimension
  AnalyticSetLocalDepth AnalyticZeroDepthPointGerm SetGermUP SetGermOrder
  SetGermBoundary
  SetGermSealed AnalyticDepthSealed GermVanishingSealed IdealVarietyGermSealed
  SmoothCompactSet SmoothTestSpaces CurrentSpaces CurrentDirac
  CurrentCompactSmoothValue
  CurrentSupportGeometry CurrentSupportAgreement CurrentSupportExtensionality
  CurrentContraction CurrentContractionSupport CurrentTestContractionSupport
  CurrentScalarPlateau CurrentNeighbourhoodCutoff FlatCurrentsUP
  CurrentFlatPointSupport IntegralCurrentClassesUP IntegralCurrentLocalClasses
  AnalyticChainUP AnalyticChainBlockTranslation AnalyticChainLocalSupportHull.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticZeroSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation e := (@coordinate_basis R n).
Local Notation he := (@coordinate_basisP R n).
Local Notation germ := (@set_germ (Topological.clone XT _) 0).
Local Notation shift := (@analytic_block_translate_set R n).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation CT := (@current_space R h2 n W hW 0%N).
Local Notation spt := (@current_support R h2 n W hW 0%N).
Variable T : CT.
Variable a : X.

(** Source for [analytic_chain_zero_isolated_support]:
    the degree-zero case of the support stratification in
    Federer 4.2.28, p. 434, by the depth-zero point germ
    of corrected 3.4.8(11). *)
Theorem analytic_chain_zero_isolated_support :
  @is_analytic_chain R h2 n W hW 0%N T -> spt T a ->
  exists O : set X, @open XT O /\ O a /\ O `<=` W /\
    (spt T `&` O) `<=` [set a].
Proof.
move=> [_ hDim _] ha.
have [hI [hVar hSub hDepth]] :=
  @analytic_chain_local_support_hull R n (spt T) a.
pose alpha := @IdealVarietyGerm.value R X NX hNX 0 _ hI.
have hNE : alpha <> germ set0.
  move=> hEmpty.
  apply: (@analytic_set_translated_nonempty R n (spt T) a ha).
  apply: set_germ_subset_empty.
  rewrite -hEmpty; exact hSub.
have hDepth0 :
    @AnalyticDepth.value R X ip hB n e he (dual_basis he)
    (@AnalyticSetIdeal.value R X NX hNX 0 alpha) = 0%N.
  apply/eqP; rewrite /alpha hDepth -leqn0; exact: hDim a ha.
have hDual i j : dual_basis he i (e j) = if i == j then 1 else 0
  by rewrite dual_basisE eq_sym.
have eAlpha := @analytic_zero_depth_point_germ R X ip hB n e he
  (dual_basis he) hDual alpha hVar hNE hDepth0.
have hSubA : set_germ_subset (germ (shift a (spt T))) (germ [set 0]).
  rewrite -eAlpha; exact hSub.
have [N [hN [hN0 hPoint]]] :=
  (@set_germ_subset_original (Topological.clone XT _) 0
    (shift a (spt T)) [set 0]).1 hSubA.
have hOpenW : @open XT W.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX W x).1 (@hW x hx).
pose O := W `&` shift (-a) N.
exists O; split.
- exact: openI hOpenW (@analytic_block_translate_open R n (-a) N hN).
split.
- split; first exact ha.1.
  by change (N (-a+a)); rewrite addNr.
split; first by move=> x [].
move=> x [hx [hxW hxN]].
have hX : shift a (spt T) (-a+x).
  by change (spt T (a+(-a+x))); rewrite addrA addrN add0r.
have h0 : -a+x = 0 := hPoint (-a+x) hX hxN.
change (x = a).
by have := congr1 (fun y : X => a+y) h0; rewrite addrA addrN add0r addr0.
Qed.

(** Source for [analytic_chain_zero_point_germ]:
    the local scalar coefficient on the isolated point in
    Federer 4.2.28, p. 434, using the flat point-current
    result of 4.1.15 before obtaining integrality. *)
Theorem analytic_chain_zero_point_germ :
  @is_analytic_chain R h2 n W hW 0%N T -> spt T a ->
  exists (O : set X) (c : R), @open XT O /\ O a /\ O `<=` W /\
    spt (T - c *: @dirac_current R h2 n W hW a) `<=` W `\` O.
Proof.
move=> hT ha.
have [hTIF _ _] := hT.
have [O [hO [haO [hOW hOnly]]]] := analytic_chain_zero_isolated_support hT ha.
pose K := @smooth_compact_singleton R X NX hNX W a ha.1.
have hKO : smooth_compact_carrier K `<=` O by move=> x ->.
have [gamma [hGamma [V [hV [hKV [hVO hOne]]]]]] :=
  @current_neighbourhood_scalar_cutoff R h2 n W hW K O hO hKO hOW.
pose g := smooth_test_inclusion (@current_smooth_space_laws R h2 n W hW 0%N)
  gamma.
pose Q := @current_contraction R h2 n 0%N 0%N W hW g T.
have hFlat : @is_flat_current R h2 n 0%N W hW Q :=
  (@locally_integral_flat_current_is_locally_flat R h2 n 0%N W hW T hTIF) gamma.
have hQs : spt Q `<=` [set a].
  move=> x hx.
  have hxT := @current_contraction_support_subset R h2 n 0%N 0%N W hW g T x hx.
  have hxG := @current_contraction_test_support_subset R h2 n 0%N 0%N W hW
    gamma T x hx.
  exact: (@hOnly x (conj hxT (@hGamma x hxG))).
have hQSupport : spt Q = [set a] \/ spt Q = set0.
  case: (pselect (spt Q a))=> hQa.
  - left; apply/seteqP; split; first exact hQs.
    by move=> x ->.
  right; apply/seteqP; split; last by move=> x [].
  move=> x hx; have e : x = a := @hQs x hx.
  by move: hx; rewrite e.
have hComp : @compact XT (spt Q).
  case: hQSupport=> ->; first exact: compact_set1.
  exact: compact0.
have eQ := @current_flat_zero_point_support R h2 n W hW a ha.1 Q
  hFlat hQs hComp.
pose c := @current_compact_total R h2 n W hW Q hComp.
have hAgree (psi : @current_test_space R h2 n W hW 0%N) :
    @current_test_support R h2 n 0%N W hW psi `<=` V ->
    @current_value R h2 n W hW 0%N T psi =
      @current_value R h2 n W hW 0%N Q psi.
  move=> hPsi; rewrite current_contraction_evaluation.
  by rewrite (@current_scalar_test_local_plateau
    R h2 n 0%N W hW V g hOne psi hPsi).
have hSpt := @current_support_difference_agreement R h2 n 0%N W hW T Q V
  hV hAgree.
exists V, c; split=> //.
split; first exact: (hKV a (erefl a)).
split; first exact: subset_trans hVO hOW.
by rewrite -eQ.
Qed.
End AnalyticZeroSupport.
