(** Federer (1969), 4.2.29, p. 435. In complex dimension
    zero a positive block is the scalar unit point current,
    and the local coefficient is the original integer
    multiplicity from 4.1.24. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  NormClosureLaws NormDifferentialUP HermitianRealImaginary StandardHermitian
  HolomorphicCoordinateNorm ComplexNormUP StandardHermitianCoordinates
  ComplexEuclideanCoordinates ComplexEuclideanCoordinateTopology
  FunctionalHolomorphicSubmanifoldUP FunctionalHolomorphicPoint
  ExteriorGrading ExteriorMaps SimpleZeroDegree ComplexOrientation
  CurrentCoefficientNorms CurrentSpaces PointMultivectorCurrentSealed
  CurrentDirac CurrentDiracDensity CurrentDiracSmooth CurrentSupportGeometry
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  IntegralCurrentClassesUP
  HausdorffMeasure HausdorffCountingMeasure MeasureBasic MeasureRestriction
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationIntegralLaws AnalyticChainBlockZero
  HolomorphicFunctionalTranslation HolomorphicPairedComponents
  HolomorphicStratumPositiveCurrent HolomorphicStratumBlockFamily
  LocallyRectifiableZeroPoint HolomorphicChainUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicChainLocalPointBlock.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation NC := (@holomorphic_coordinate_norm R n).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm hB).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).
Local Notation XI := (inner_metric_space hB).
Local Notation pair := (@complex_real_coordinate_hom R n).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation pre A := (unpair @^-1` A).
Local Notation HM k := (@hausdorff_measure R XT k).
Variables W U : set CX.
Hypothesis hW : forall x, pre W x -> norm_domain_interior NX (pre W) x.
Local Notation C := (@current_space R h2 (n+n) (pre W) hW 0%N).
Local Notation spt := (@current_support R h2 (n+n) (pre W) hW 0%N).
Local Notation Rep := (@is_integration_representable_current R h2 (n+n) 0%N
  (pre W) hW).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm
  R h2 (n+n) 0%N)).

(** Source for [holomorphic_chain_local_point_block]: the
    local degree-zero block and its exact original variation
    in Federer 4.2.29, p. 435. *)
Theorem holomorphic_chain_local_point_block (T : C) a :
  @is_holomorphic_chain R n h2 W hW U 0%N T -> U a ->
  exists (V : set CX) (Q : C) (hQ : Rep Q) (k : int),
    @open CT V /\ V a /\ V `<=` U /\
    @is_positive_holomorphic_block R h2 n 0%N W hW V Q /\
    @is_holomorphic_chain_positive R n h2 W hW V 0%N Q /\
    @is_locally_rectifiable_current R h2 (n+n) (pre W) hW 0%N Q /\
    spt Q `<=` @closure XT [set pair a] /\
    Q = @dirac_current R h2 (n+n) (pre W) hW (pair a) /\
    @CurrentOpenAmbientVariation.value R h2 (n+n) 0%N (pre W) hW Q hQ =
      measure_restrict (HM 0%N) [set pair a] /\
    spt (T - k%:~R *: Q) `<=` pre W `\` pre V.
Proof.
move=> [hU [hUW [hTR _]]] haU.
pose x := pair a.
have hCan : cancel pair unpair := @complex_real_coordinatesK R n.
have hInv : cancel unpair pair := @complex_from_real_coordinatesK R n.
have hxU : pre U x by change (U (unpair (pair a))); rewrite hCan.
have hUReal := @holomorphic_chain_real_domain_open R n U hU.
have hUWR : pre U `<=` pre W by move=> y hy; exact: (@hUW (unpair y) hy).
have [O [k [hO [hxO [hOU hEq]]]]] := @locally_rectifiable_zero_near_dirac
  R h2 (n+n) (pre W) hW T x (pre U) hTR hUReal hxU hUWR.
pose V : set CX := pair @^-1` O.
have hV : @open CT V := (@continuousP CT XT pair).1
  (@complex_real_coordinate_hom_continuous R n) O hO.
have haV : V a := hxO.
have hVU : V `<=` U.
  move=> b hb; have h := @hOU (pair b) hb.
  by move: h; change (U (unpair (pair b)) -> U b); rewrite hCan.
have hVW := subset_trans hVU hUW.
have hEO : pre V = O.
  apply/seteqP; split=> y.
  - by change (O (pair (unpair y)) -> O y); rewrite hInv.
  by change (O y -> O (pair (unpair y))); rewrite hInv.
pose D : set CX := [set b | V (a+b)].
have hD : @open CT D := @open_comp CT CT (fun b => a + b) V
  (fun b _ => @real_norm_metric_translate_continuous R XR NC hNC a b) hV.
have hD0 : D 0 by change (V (a+0)); rewrite addr0.
have hFunc := @functional_holomorphic_source_translation R n 0%N D [set 0]
  (-a) (@functional_holomorphic_point R n D hD hD0).
have eD : [set b | D (-a+b)] = V.
  apply: funext=> y; by change (V (a+(-a+y)) = V y); rewrite addrA addrN add0r.
have eS : [set b | [set 0] (-a+b)] = [set a].
  apply/seteqP; split=> y.
  - change (-a+y = 0 -> y = a).
    by move=> e; apply: (addrI (-a)); rewrite e addNr.
  change (y = a -> -a+y = 0).
  by move=> ->; rewrite addNr.
rewrite eD eS in hFunc.
have eX : pre [set a] = [set x].
  apply/seteqP; split=> y.
  - change (unpair y = a -> y = x).
    by move=> e; rewrite -[y]hInv e.
  change (y = x -> unpair y = a).
  by move=> ->; exact: hCan a.
have hx : pre [set a] x by rewrite eX.
have hMass : (HM 0%N (pre [set a]) < +oo)%E.
  by rewrite eX hausdorff_zero_singleton ltry.
have hClosed : @closed XT [set x].
  exact: accessible_closed_set1 (hausdorff_accessible (@metric_hausdorff R
  XT)) x.
have hFront : pre V `&` @closure XT (pre [set a]) `<=` pre [set a] `|` set0.
  rewrite eX -((@closure_id XT [set x]).1 hClosed).
  by move=> y [_ hy]; left.
have hNull : @hausdorff_measure R XI 0%N set0 = 0%E :=
  measure_empty (@hausdorff_measure_is_measure R XI 0%N).
have [zeta [Q [hQ [hZeta [hPosZ [hAct [hR [hPos [hSup [_ hMu]]]]]]]]]] :=
  @holomorphic_stratum_positive_current R h2 n 0%N W V [set a] hW hVW
    hFunc x hx set0 hMass hFront hNull.
pose B := @connected_component XT (pre [set a]) x.
have eB : B = [set x].
  apply/seteqP; split.
  - by rewrite -eX; exact: (@connected_component_sub XT (pre [set a]) x).
  move=> y; change (y = x -> B y).
  by move=> ->; exact: (@connected_component_refl XT (pre [set a]) x hx).
have hxB : B x by rewrite eB.
have hxW := @hUWR x hxU.
pose b : set_type (B : set XT) := exist _ x (mem_set hxB).
have hUnit : zeta b = @current_scalar_multivector_unit R (n+n).
  exact: (simple_zero_iff _).1 (submanifold_orienting_simple hZeta b).
have hPoint := @analytic_zero_block_point_orientation_action R (n+n)
  h2 (pre W) hW B x hxB hxW zeta eB.
have hDir := @dirac_current_point_multivector R h2 (n+n) (pre W) hW x hxW.
change (@is_submanifold_orientation_current R h2 (n+n) 0%N (pre W) hW B zeta
  (@PointMultivectorCurrent.value R h2 (n+n) 0%N (pre W) hW x hxW (zeta b)))
  in hPoint.
rewrite hUnit -hDir in hPoint.
have eQ := @submanifold_orientation_current_unique R h2 (n+n) 0%N (pre W)
  hW B zeta Q (@dirac_current R h2 (n+n) (pre W) hW x) hAct hPoint.
have hBlock : @is_positive_holomorphic_block R h2 n 0%N W hW V Q.
  exists [set a]; split.
  - exists [set a]; split=> //; exists a; split=> //.
    symmetry; apply/seteqP; split; first exact: (@connected_component_sub CT
  [set a] a).
    move=> y; change (y = a -> @connected_component CT [set a] a y).
    by move=> ->; exact: (@connected_component_refl CT [set a] a (erefl _)).
  have e : B = pre [set a] by rewrite eB eX.
  have hAll : exists z : set_type (B : set XT) -> VT,
      @is_submanifold_orienting_field R h2 (n+n) 0%N B z /\
      (forall b, @positive_complex_vector R CX 0%N
        (exterior_power_map (hom_as_linear unpair) 0%N (z b))) /\
      @is_submanifold_orientation_current R h2 (n+n) 0%N (pre W) hW B z Q.
    by exists zeta; split=> //; split.
  by rewrite e in hAll.
exists V, Q, hQ, k; do 6 (split=> //).
split; first by rewrite -eB.
split; first exact eQ.
split.
- transitivity (measure_restrict (HM 0%N) B); first exact hMu.
  by rewrite eB.
by rewrite eQ hEO.
Qed.
End HolomorphicChainLocalPointBlock.
