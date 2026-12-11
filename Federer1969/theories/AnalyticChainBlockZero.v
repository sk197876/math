(** Federer (1969), 4.2.28, p. 433. A zero-dimensional
    analytic block is a point. The normalized zero-vector
    selects its signed unit point current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  FunctionalAnalyticSubmanifoldUP FunctionalAnalyticManifold
  FunctionalAnalyticContainment AnalyticSubmanifoldUP EuclideanSubmanifoldUP
  EuclideanSubmanifoldComponents ConnectedZeroSubmanifold
  CurrentSpaces CurrentVectorSpaces CurrentCoefficientNorms
  CurrentSupportGeometry CurrentSupportNegate
  ExteriorGrading ExteriorPowers ZeroDegreeCovectorNorm ExteriorNorm
  OpenSubspaceMeasure HausdorffMeasure HausdorffCountingMeasure
  PointMassMeasure PointMassIntegral MeasureUP MeasureBasic PartialFunctionUP
  SubmanifoldOrientationCurrentUP PointMultivectorCurrentSealed
  CurrentDirac CurrentDiracDensity CurrentDiracSmooth DiracCurrentBounds
  SmoothCompactSet IntegralPolyhedralZeroLipschitzImage
  IntegralCurrentClassesUP IntegralCurrentLocalClasses RectifiableCurrentNegate
  RectifiableCurrentApproximationUP RectifiableZeroPolyhedral
  AnalyticSetLocalDepth
  AnalyticChainUP AnalyticChainOrientationAlgebra AnalyticChainOrientationField
  AnalyticChainBlockCurrentGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticZeroBlock.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).

(** Source for [analytic_zero_block_component_singleton]:
    a zero-dimensional component in the analytic blocks of
    Federer 4.2.28, p. 433 is a singleton by its analytic charts. *)
Lemma analytic_zero_block_component_singleton (U S : set X) b :
  @is_functional_analytic_submanifold R n 0%N U S -> S b ->
  @connected_component XT S b = [set b].
Proof.
move=> hS hb.
apply: (@connected_zero_submanifold_singleton R n 1%N _ b).
- exact: (@component_connected XT S b).
- apply: (@euclidean_submanifold_component R n 0%N 1%N S b).
  exact: analytic_submanifold_class_one
    (functional_analytic_submanifold_analytic hS).
exact: (@connected_component_refl XT S b hb).
Qed.

Hypothesis h2 : (1 + 1 : R) != 0.
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation CT := (@current_space R h2 n W hW 0%N).
Local Notation Rect := (@is_rectifiable_current R h2 n W hW 0%N).
Local Notation spt := (@current_support R h2 n W hW 0%N).
Local Notation dirac := (@dirac_current R h2 n W hW).
Local Notation V := (exterior_power X 0%N).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm
  R h2 n 0%N)).
Local Notation HS := (@hausdorff_measure R XT 0%N).

(** Source for [analytic_zero_block_point_orientation_action]:
    the Hausdorff orientation action of Federer 4.2.28, p. 433
    on a singleton is the original point pairing of 4.1.9,
    p. 363, by H^0 being counting measure. *)
Lemma analytic_zero_block_point_orientation_action (B : set X) (b : X)
    (hb : B b) (hbW : W b) (zeta : set_type (B : set XT) -> VT) :
  B = [set b] ->
  let q : set_type (B : set XT) := exist _ b (mem_set hb) in
  @is_submanifold_orientation_current R h2 n 0%N W hW B zeta
    (@PointMultivectorCurrent.value R h2 n 0%N W hW b hbW (zeta q)).
Proof.
move=> eB q phi.
pose BT := [the choiceType of set_type (B : set XT)].
have hOnly (t : BT) : t = q.
  apply: val_inj.
  have hSub : B `<=` [set b] by rewrite eB.
  exact: (hSub (set_val t) (set_valP t)).
have eMeasure : @open_subspace_measure R XT B HS = @point_mass R BT q.
  apply: funext=> A.
  rewrite /open_subspace_measure.
  case: (pselect (A q)) => hA.
  - rewrite (@point_mass_in R BT q A hA).
    have eA : @set_val XT B @` A = [set b].
      apply/seteqP; split.
      + by move=> x [t ht <-]; rewrite (hOnly t).
      by move=> x ->; exists q.
    by rewrite eA hausdorff_zero_singleton.
  rewrite (@point_mass_out R BT q A hA).
  have eA : @set_val XT B @` A = set0.
    apply/seteqP; split; last by move=> x [].
    move=> x [t ht _]; apply: hA.
    by rewrite (hOnly t) in ht.
  by rewrite eA measure_empty //; exact: hausdorff_measure_is_measure.
rewrite /is_submanifold_oriented_integral eMeasure PointMultivectorCurrent.laws.
exact: (@point_mass_real_integral R BT q _).
Qed.

(** Source for [analytic_zero_block_compact_orientation_current]:
    the two zero-dimensional currents in Federer 4.2.28, p. 433
    are the signed unit point currents of the original normalized
    zero-vector. They are actual rectifiable analytic chains in W. *)
Theorem analytic_zero_block_compact_orientation_current (U S : set X)
    (b : X) (f : 'I_(n - 0) -> X -> R) (g : X -> R) (D : X -> 'I_(n - 0) ->
      Hom X R^o) :
  @is_functional_analytic_presentation R n 0%N U S f g -> S b -> U `<=` W ->
  (forall x, U x -> forall i,
    has_norm_differential NX (fun t : R^o => `|t|) U (f i) x (D x i)) ->
  let B := @connected_component XT S b in
  let zeta := @analytic_block_field R h2 n 0%N (leq0n n) D B in
  exists T : CT,
    @is_submanifold_orientation_current R h2 n 0%N W hW B zeta T /\
    (T = dirac b \/ T = - dirac b) /\ Rect T /\ Rect (-T) /\
    @is_analytic_chain R h2 n W hW 0%N T /\
    @is_analytic_chain R h2 n W hW 0%N (-T) /\ spt T = B.
Proof.
move=> hP hb hUW hD B zeta.
have hS := (@functional_analytic_presentation_exists R n 0%N U S).2
  (ex_intro _ f (ex_intro _ g hP)).
have eB : B = [set b] := @analytic_zero_block_component_singleton U S b hS hb.
have hbU := ((hP.2.2.2.2.1 b).1 hb).1.
have hbW := hUW b hbU.
have hbB : B b by rewrite eB.
pose q : set_type (B : set XT) := exist _ b (mem_set hbB).
pose P := @PointMultivectorCurrent.value R h2 n 0%N W hW b hbW.
pose T := P (zeta q).
have hAct := @analytic_zero_block_point_orientation_action B b hbB hbW zeta eB.
pose c := exterior_zeroth_inverse X (zeta q).
have eZ : exterior_zeroth_inclusion X c = zeta q :=
  @exterior_zeroth_inverseK R X (zeta q).
have hInd := @analytic_block_independent R n 0%N U S f g hP D hD b hb.
have hUnit : exterior_norm h2 hB (zeta q) = 1 :=
  @analytic_block_zeta_unit R h2 n 0%N (leq0n n) (D b) hInd.
have hc : `|c| = 1.
  by move: hUnit; rewrite -eZ zeroth_exterior_scalar_norm.
have eT : T = c *: dirac b.
  rewrite /T -eZ.
  have e : exterior_zeroth_inclusion X c =
      c *: @current_scalar_multivector_unit R n.
    rewrite /current_scalar_multivector_unit -linearZ.
    change (exterior_zeroth_inclusion X c = exterior_zeroth_inclusion X (c*1)).
    by rewrite mulr1.
  rewrite e (linZ (hom_linear P)).
  have ePoint : P (@current_scalar_multivector_unit R n) = dirac b :=
    esym (@dirac_current_point_multivector R h2 n W hW b hbW).
  change (c *: P (@current_scalar_multivector_unit R n) = c *: dirac b).
  by rewrite ePoint.
have hSign : T = dirac b \/ T = - dirac b.
  rewrite eT.
  case: (lerP 0 c) => hC.
  - have hOne : c = 1 by move: hc; rewrite ger0_norm.
    by left; rewrite hOne scale1r.
  have hNeg : -c = 1 by move: hc; rewrite ler0_norm // ltW.
  have hNegOne : c = -1.
    by have := congr1 (fun t : R => - t) hNeg; rewrite opprK.
  by right; rewrite hNegOne scaleN1r.
pose K := @smooth_compact_singleton R X NX hNX W b hbW.
have hRectD : @is_rectifiable_current_supported_in R h2 n 0%N W hW K (dirac b).
  apply: (@rectifiable_zero_polyhedral_iff R h2 n W hW K (dirac b)).2.
  exact: (@integral_polyhedral_dirac_in_index R h2 n W hW K b (erefl b)).
have hRect : Rect (dirac b) by exists K.
have hRectOpp : Rect (-dirac b) by exists K; exact: rectifiable_current_negate.
have eSpt : spt (dirac b) = B
  by rewrite eB (@dirac_current_support R h2 n W hW b).
have hAnalytic : @is_analytic_chain R h2 n W hW 0%N (dirac b).
  constructor; last by [].
  - exact: locally_rectifiable_current_is_integral_flat
      (global_rectifiable_current_is_local hRect).
  move=> a ha.
  have haB : B a by rewrite -eSpt.
  have haU : U a := @functional_analytic_domain_containment R n 0%N U S hS
    a (@connected_component_sub XT S b a haB).
  have haC : @closure XT B a := subset_closure haB.
  have [hDepth _] := @analytic_block_local_depths R n 0%N U S b f g a
    hP hb haU haC.
  have hSub : spt (dirac b) `<=` @closure XT B.
    by rewrite eSpt; exact: (@subset_closure XT B).
  exact: leq_trans (@analytic_block_local_depth_mono R n _ _ a hSub) hDepth.
have hAnalyticOpp := analytic_chain_negate hAnalytic.
exists T; split; first exact hAct.
split; first exact hSign.
case: hSign => ->; first by do 3 (split=> //).
by rewrite opprK current_support_negate; do 3 (split=> //).
Qed.
End AnalyticZeroBlock.
