(** Federer (1969), 4.2.29, p. 434. The sum of two positive
    original holomorphic chains is positive. Take a common
    stratum family for the union of their supports. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  HolomorphicCoordinateNorm ComplexNormUP StandardHermitianCoordinates
  ComplexEuclideanCoordinates TopologicalBorel HausdorffMeasure
  HolomorphicSetLocalDepth TopologicalGroupUP
  CurrentSpaces CurrentIntegrationCriterion CurrentSupportGeometry
  CurrentSupportExtensionality CurrentSupportLinearUnion CurrentAboveDimension
  CurrentDirac CurrentOpenAmbientVariationSealed IntegralCurrentClassesUP
  MeasureRestriction MeasureBasic
  HolomorphicChainUP HolomorphicChainGroup HolomorphicChainSupportDepth
  LocallyRectifiableCurrentRepresentation HolomorphicChainLocalBlockAction
  HolomorphicChainLocalPointBlock HolomorphicPositiveLocality
  HolomorphicAdditionOnBlocks.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicChainPositiveAddition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation X := (R_n R (n+n)).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm hB).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).
Local Notation pair := (@complex_real_coordinate_hom R n).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation pre A := (unpair @^-1` A).
Local Notation p m := (m+m)%N.
Local Notation HM k := (@hausdorff_measure R XT k).
Variables W U : set CX.
Hypothesis hW : forall x, pre W x -> norm_domain_interior NX (pre W) x.
Local Notation C m := (@current_space R h2 (n+n) (pre W) hW (p m)).
Local Notation spt m := (@current_support R h2 (n+n) (pre W) hW (p m)).
Local Notation Hol m T := (@is_holomorphic_chain R n h2 W hW U m T).
Local Notation Z m T := (@holomorphic_chain_complex_support R n h2 W hW (p m)
  T).
Local Notation Rep m := (@is_integration_representable_current
  R h2 (n+n) (p m) (pre W) hW).
Local Notation Pos V m Q := (@is_holomorphic_chain_positive R n h2 W hW V m Q).

(** Source for [federer_4_2_29_holomorphic_chain_positive_add]:
    the positive sum assertion in Federer 4.2.29, p. 434,
    for the original orientation and variation. *)
Theorem federer_4_2_29_holomorphic_chain_positive_add m (T S : C m) :
  Hol m T -> Hol m S -> Pos U m T -> Pos U m S -> Pos U m (T+S).
Proof.
move=> hHolT hHolS hPosT hPosS.
have [hU [hUW [hRT [hBT hDT]]]] := hHolT.
have [_ [_ [hRS [hBS hDS]]]] := hHolS.
have hSubgroup := @federer_4_2_29_holomorphic_chain_subgroup R n m h2 W hW U
  hU hUW.
have hHol := subgroup_mul hSubgroup hHolT hHolS.
have [hRealU [hSubU [hRect [_ hDepth]]]] := hHol.
have hT := @locally_rectifiable_current_representable R h2 (n+n) (p m) (pre
  W) hW T hRT.
have hS := @locally_rectifiable_current_representable R h2 (n+n) (p m) (pre
  W) hW S hRS.
have hTS := @locally_rectifiable_current_representable R h2 (n+n) (p m) (pre
  W) hW (T+S) hRect.
apply: (@holomorphic_chain_positive_of_complex_local R h2 n m W U hW (T+S) hTS).
move=> a ha haTS.
have hUR : pre U `<=` pre W by move=> x hx; exact: (@hUW (unpair x) hx).
have hmn : (m <= n)%N.
  case: (leqP m n)=> // hNM.
  have hDegree : (n+n < p m)%N.
    have hLe : (n+n <= n+m)%N by rewrite leq_add2l; exact: ltnW hNM.
    have hLt : (n+m < m+m)%N by rewrite ltn_add2r.
    exact: leq_ltn_trans hLe hLt.
  have eq := @current_above_dimension R h2 (n+n) (p m) hDegree (pre W) hW (T+S).
  exfalso.
  exact: (@current_empty_support_iff_zero R h2 (n+n) (p m) (pre W) hW
  (T+S)).2 eq (pair a) haTS.
clear hSubgroup hHol hRect hRealU hSubU hDepth.
move: m T S hHolT hHolS hRT hRS hBT hBS hDT hDS hT hS hTS hPosT hPosS hmn haTS=>
  [|j] T S hHolT hHolS hRT hRS hBT hBS hDT hDS hT hS hTS hPosT hPosS hmn haTS.
- have [V [Q [hQ [k [hV [haV [hVU [_ [hPosQ [_ [hSup [eQ [hVar
  hEqT]]]]]]]]]]]]] :=
    @holomorphic_chain_local_point_block R h2 n W U hW T a hHolT ha.
  have [Y [P [hP [l [hY [haY [hYU [_ [_ [_ [_ [eP [_ hEqS]]]]]]]]]]]]] :=
    @holomorphic_chain_local_point_block R h2 n W U hW S a hHolS ha.
  pose O := V `&` Y.
  have hO : @open CT O := openI hV hY.
  have hOU : O `<=` U by move=> x [hx _]; exact: hVU x hx.
  have hOV : O `<=` V by move=> x [].
  have hOW : pre O `<=` pre W by move=> x hx; exact: hUR x (@hOU _ hx).
  have hRO := @holomorphic_chain_real_domain_open R n O hO.
  have hQT := @holomorphic_chain_positive_subopen R h2 n 0%N W U hW T hT O
  hOU hPosT.
  have hQS := @holomorphic_chain_positive_subopen R h2 n 0%N W U hW S hS O
  hOU hPosS.
  have hQO := @holomorphic_chain_positive_subopen R h2 n 0%N W V hW Q hQ O
  hOV hPosQ.
  have epq : P = Q by rewrite eQ eP.
  have haO : O a by split.
  exists O; split=> //; split=> //.
  pose I := [the finType of 'I_1].
  pose B := [set pair a].
  have hNull := measure_empty (@hausdorff_measure_is_measure R XT 0%N).
  have hB : B `<=` pre O.
    have hCan : cancel pair unpair := @complex_real_coordinatesK R n.
    move=> x; change (x = pair a -> O (unpair x)).
    by move=> ->; rewrite hCan.
  have hData (i : I) : @is_holomorphic_chain_positive R n h2 W hW O 0%N Q /\
      B `<=` pre O /\ spt 0%N Q `<=` @closure XT B /\
      @CurrentOpenAmbientVariation.value R h2 (n+n) 0%N (pre W) hW Q hQ =
        measure_restrict (HM 0%N) B :=
    conj hQO (conj hB (conj hSup hVar)).
  have hBorel (i : I) : @borel_set XT B.
    apply: closed_borel_set; apply: accessible_closed_set1.
    exact: hausdorff_accessible (@metric_hausdorff R XT).
  have hDisj (i r : I) x : B x -> B x -> i = r.
    by move=> _ _; rewrite (ord1 i) (ord1 r).
  have hSep (i r : I) : i <> r -> B `&` @closure XT B `<=` (@set0 X).
    by rewrite (ord1 i) (ord1 r)=> h; case: (h (erefl _)).
  apply: (@holomorphic_positive_addition_on_blocks R h2 n 0%N W O hW
    hRO hOW I (fun _ => Q) (fun _ => hQ) (fun _ => B) set0
    hNull hData hBorel hDisj hSep T S hT hS hTS
    (fun _ => k%:~R) (fun _ => l%:~R) hQT hQS).
  + rewrite big_ord_recl big_ord0 addr0=> x hx.
    have [hW' hV'] := @hEqT x hx.
    by split=> //; move=> [h _]; exact: hV' h.
  rewrite big_ord_recl big_ord0 addr0 -epq=> x hx.
  have [hW' hY'] := @hEqS x hx.
  by split=> //; move=> [_ h]; exact: hY' h.
pose m := j.+1.
pose Z0 := Z m T `|` Z m S.
have haZ : Z0 a.
  have h := @current_support_linear_union R h2 (n+n) (p m) (pre W) hW
    1 T S (pair a).
  rewrite scale1r in h.
  exact: h haTS.
have hD : (@holomorphic_set_local_depth R n Z0 a <= m)%N.
  case: (pselect (Z m T a))=> haT; case: (pselect (Z m S a))=> haS.
  - apply: leq_trans (@holomorphic_chain_local_depth_union R n _ _ a) _.
    by rewrite geq_max (hDT a ha haT) (hDS a ha haS).
  - rewrite /Z0 (@holomorphic_chain_missing_support_union R n h2 W hW (p m) S
      _ a (@hUW a ha) haS).
    exact: hDT a ha haT.
  - rewrite /Z0 setUC (@holomorphic_chain_missing_support_union R n h2 W hW
  (p m) T
      _ a (@hUW a ha) haT).
    exact: hDS a ha haS.
  by exfalso; case: haZ=> h; [exact: haT h | exact: haS h].
have [V [I [Q [hQ [B [E [hV [haV [hVU [hDisj [hData [hNull [hSep
  hAll]]]]]]]]]]]]] :=
  @holomorphic_chain_local_block_hull R h2 n j W U hW Z0 a hmn hU hUW ha haZ hD.
have [c hEqT] := @hAll T hRT hBT (fun x hx => or_introl hx.1).
have [d hEqS] := @hAll S hRS hBS (fun x hx => or_intror hx.1).
have hRV := @holomorphic_chain_real_domain_open R n V hV.
have hVW : pre V `<=` pre W by move=> x hx; exact: hUR x (@hVU _ hx).
have hQT := @holomorphic_chain_positive_subopen R h2 n m W U hW T hT V hVU
  hPosT.
have hQS := @holomorphic_chain_positive_subopen R h2 n m W U hW S hS V hVU
  hPosS.
have hB i := conj (hData i).2.1 (hData i).2.2.2.2.
have hBorel i := (hData i).2.2.2.1.
exists V; split=> //; split=> //.
exact: (@holomorphic_positive_addition_on_blocks R h2 n m W V hW
  hRV hVW I Q hQ B E hNull hB hBorel hDisj hSep T S hT hS hTS
  (fun i => (c i)%:~R) (fun i => (d i)%:~R) hQT hQS hEqT hEqS).
Qed.
End HolomorphicChainPositiveAddition.
