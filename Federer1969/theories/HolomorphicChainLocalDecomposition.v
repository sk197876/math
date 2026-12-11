(** Federer (1969), 4.2.29, p. 435. The local holomorphic
    blocks give the exact open restriction of the original
    current and its ambient variation on every subset. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  HolomorphicCoordinateNorm ComplexNormUP StandardHermitianCoordinates
  ComplexEuclideanCoordinates TopologicalBorel HausdorffMeasure
  CurrentSpaces CurrentIntegrationCriterion CurrentSupportGeometry
  CurrentSupportExtensionality CurrentOpenRestriction CurrentAboveDimension
  CurrentOpenAmbientVariationSealed CurrentOpenBlockSumVariation
  CurrentMeasurableRestriction CurrentDomain CurrentAmbientBlockSumRestriction
  CurrentBlockLocalRestriction CurrentMassSealed CurrentMassFiniteAlgebra
  CurrentOpenAmbientVariationLaws IntegralCurrentClassesUP MeasureRestriction
  MeasureBasic MeasureAlmostBasic HolomorphicChainUP HolomorphicChainGroup
  HolomorphicOpenPositiveTrace MeasureAlmostUP NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  LocallyRectifiableCurrentRepresentation HolomorphicStratumBlockFamily
  HolomorphicChainLocalBlockAction HolomorphicChainLocalPointBlock
  HolomorphicBlockSign.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicChainLocalDecomposition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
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
Local Notation p := (m+m)%N.
Local Notation HM := (@hausdorff_measure R XT p).
Variables W U : set CX.
Hypothesis hW : forall x, pre W x -> norm_domain_interior NX (pre W) x.
Local Notation C := (@current_space R h2 (n+n) (pre W) hW p).
Local Notation spt := (@current_support R h2 (n+n) (pre W) hW p).
Local Notation Hol T := (@is_holomorphic_chain R n h2 W hW U m T).
Local Notation Z T := (@holomorphic_chain_complex_support R n h2 W hW p T).
Local Notation Rep := (@is_integration_representable_current R h2 (n+n) p
  (pre W) hW).
Local Notation Bl V Q := (@is_positive_holomorphic_block R h2 n m W hW V Q).
Local Notation Pos V Q := (@is_holomorphic_chain_positive R n h2 W hW V m Q).
Local Notation var Q hQ := (@CurrentOpenAmbientVariation.value
  R h2 (n+n) p (pre W) hW Q hQ).
Local Notation hReal V hV := (@holomorphic_chain_real_domain_open R n V hV).
Local Notation inside V hV := (@current_block_open_interior R (n+n) (pre V)
  (hReal V hV)).
Local Notation restrict V hV hVP := (@current_open_restriction R h2 (n+n) p
  (pre V) (pre W) (inside V hV) hW hVP).
Local Notation WT := (current_domain R (n+n) (pre W)).

Variable T : C.
Variable hT : Rep T.
Variable a : CX.

(** Source for [holomorphic_chain_local_block_decomposition]:
    the two local identities and positive coefficient
    assertion of Federer 4.2.29, p. 435. The open restriction
    is the original current on the paired real open domain.
    Its variation identity is on every ambient subset. *)
Definition holomorphic_chain_local_block_decomposition :=
  exists (V : set CX) (hV : @open CT V) (hVP : pre V `<=` pre W)
    (I : finType) (Q : I -> C) (hQ : forall i, Rep (Q i)) (k : I -> int),
    V a /\ V `<=` U /\ (forall i, Bl V (Q i)) /\
    (Pos U T -> forall i, (0 < k i)%R) /\
    @current_measurable_restriction R h2 (n+n) p (pre W) hW T hT
      [set x : WT | pre V (set_val x)]
      (@current_open_subset_measurable R h2 (n+n) p (pre W) (pre V)
        hW (hReal V hV) T hT) = \sum_i (k i)%:~R *: Q i /\
    restrict V hV hVP T = \sum_i (k i)%:~R *: restrict V hV hVP (Q i) /\
    forall A : set X,
      var T hT (pre V `&` A) = \sum_i (`|(k i)%:~R|%:E * var (Q i) (hQ i) A)%E.

(** Source for [decomposition_from_disjoint_blocks]: the exact current and
  variation identities for the selected blocks, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma decomposition_from_disjoint_blocks (V : set CX) (hV : @open CT V)
    (hVP : pre V `<=` pre W) (I : finType) (Q : I -> C) (hQ : forall i, Rep
  (Q i))
    (k : I -> int) (B : I -> set X) (E : set X) :
  V a -> V `<=` U ->
  (forall i j x, B i x -> B j x -> i = j) ->
  (forall i, Bl V (Q i) /\ Pos V (Q i) /\ @borel_set XT (B i) /\
    B i `<=` pre V /\ spt (Q i) `<=` @closure XT (B i) /\
    var (Q i) (hQ i) = measure_restrict HM (B i)) ->
  HM E = 0%E ->
  (forall i j, i <> j -> B i `&` @closure XT (B j) `<=` E) ->
  spt (T - \sum_i (k i)%:~R *: Q i) `<=` pre W `\` pre V ->
  holomorphic_chain_local_block_decomposition.
Proof.
move=> ha hVU hDisj hB hNull hSep hSum.
have hData i : @borel_set XT (B i) /\ B i `<=` pre V /\ var (Q i) (hQ i) (~`
  B i) = 0%E.
  have [_ [_ [hBo [hi [_ e]]]]] := hB i.
  split=> //; split=> //.
  by rewrite e /measure_restrict setICr (measure_empty
  (@hausdorff_measure_is_measure R XT p)).
have hFinish (J : finType) (f : J -> I) (hf : injective f) :
  (Pos U T -> forall j, (0 < k (f j))%R) ->
  (\sum_j (k (f j))%:~R *: Q (f j)) = (\sum_i (k i)%:~R *: Q i) ->
  holomorphic_chain_local_block_decomposition.
  move=> hSign e.
  have hEq : spt (T - \sum_j (k (f j))%:~R *: Q (f j)) `<=` pre W `\` pre V.
    by rewrite e.
  have hD j l x : B (f j) x -> B (f l) x -> j = l.
    by move=> hj hl; apply: hf; exact: (@hDisj _ _ x hj hl).
  have [hAction hVar] := @current_open_block_sum_variation R h2 (n+n) p
    (pre W) (pre V) hW (hReal V hV) hVP J T hT (fun j => Q (f j))
    (fun j => hQ (f j)) (fun j => (k (f j))%:~R) (fun j => B (f j))
    (fun j => hData (f j)) hD hEq.
  have hAmbient := @current_ambient_block_sum_restriction R h2 (n+n) p
    (pre W) (pre V) hW (hReal V hV) J T hT (fun j => Q (f j))
    (fun j => hQ (f j)) (fun j => (k (f j))%:~R) (fun j => B (f j))
    (fun j => (hData (f j)).2) hEq.
  exists V, hV, hVP, J, (fun j => Q (f j)), (fun j => hQ (f j)), (fun j => k
  (f j)).
  exact (conj ha (conj hVU (conj (fun j => (hB (f j)).1)
    (conj hSign (conj hAmbient (conj hAction hVar)))))).
case: (pselect (Pos U T))=> hPos.
- have hPosV : Pos V T.
    apply: (@holomorphic_chain_positive_representative R h2 n m W hW T hT V).2.
    have h := (@holomorphic_chain_positive_representative R h2 n m W hW T hT
  U).1 hPos.
    have hm := distribution_representation_measure
      (normalised_distribution_representation_laws
        (@NormalisedCurrent.laws R h2 (n+n) p (pre W) hW T hT)).
    apply: (measure_null_subset hm _ h).
    by move=> x [hx hn]; split=> //; exact: hVU _ hx.
  pose active : pred I := fun i => (0 < k i)%R.
  have hDrop i : ~~ active i -> (k i)%:~R *: Q i = 0.
    rewrite /active -leNgt=> hi.
    case: (ltP (k i) 0)=> [hn | hp].
    + have hBounds l := conj (hB l).2.1 (hB l).2.2.2.
      have hNeg : ((k i)%:~R : R) < 0 by rewrite -[0]/(0%:~R) ltr_int.
      have e := @holomorphic_negative_block_current_zero R h2 n m W V hW
        (hReal V hV) hVP I Q hQ B E hNull hBounds hSep T hT
        (fun j => (k j)%:~R) hSum i hPosV hNeg.
      by rewrite e scaler0.
    have e : k i = 0 by apply/eqP; rewrite eq_le hi hp.
    by rewrite e mulr0z scale0r.
  pose J := [the finType of 'I_#|active|].
  pose f := @enum_val I active.
  apply: (@hFinish J f (@enum_val_inj I active)).
  - by move=> _ j; exact: (@enum_valP I active j).
  transitivity (\sum_(i in active) (k i)%:~R *: Q i).
  - exact: esym (big_enum_val (A:=active) (fun i => (k i)%:~R *: Q i)).
  rewrite [LHS]big_mkcond; apply: eq_bigr=> i _.
  change ((if active i then (k i)%:~R *: Q i else 0) = (k i)%:~R *: Q i).
  case e : (active i); first reflexivity.
  by symmetry; apply: hDrop; rewrite e.
apply: (@hFinish I idfun (fun _ _ h => h)); last reflexivity.
by move=> h; exact: False_ind _ (hPos h).
Qed.

(** Source for [decomposition_without_support]: the empty block family on an
  open patch missing the support, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma decomposition_without_support (V : set CX) (hV : @open CT V)
    (hVP : pre V `<=` pre W) :
  V a -> V `<=` U -> spt T `&` pre V `<=` set0 ->
  holomorphic_chain_local_block_decomposition.
Proof.
move=> ha hVU hAvoid.
pose I := [the finType of 'I_0].
have hEmpty (i : I) : False by case: i=> i; rewrite ltn0.
apply: (@decomposition_from_disjoint_blocks V hV hVP I
  (fun _ => T) (fun _ => hT) (fun _ => 0%Z) (fun _ => set0) set0 ha hVU).
- by move=> i; case: (hEmpty i).
- by move=> i; case: (hEmpty i).
- exact: measure_empty (@hausdorff_measure_is_measure R XT p).
- by move=> i; case: (hEmpty i).
rewrite big_ord0 subr0=> x hx; split; first exact hx.1.
by move=> hxV; exact: hAvoid x (conj hx hxV).
Qed.

End HolomorphicChainLocalDecomposition.

Section HolomorphicChainLocalDecompositionTheorem.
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
Variables W U : set CX.
Hypothesis hW : forall x, pre W x -> norm_domain_interior NX (pre W) x.
Local Notation p m := (m+m)%N.
Local Notation C m := (@current_space R h2 (n+n) (pre W) hW (p m)).
Local Notation spt m := (@current_support R h2 (n+n) (pre W) hW (p m)).
Local Notation Hol m T := (@is_holomorphic_chain R n h2 W hW U m T).
Local Notation Z m T := (@holomorphic_chain_complex_support R n h2 W hW (p m)
  T).
Local Notation Rep m := (@is_integration_representable_current
  R h2 (n+n) (p m) (pre W) hW).

(** Source for [federer_4_2_29_local_decomposition]: each
    point of U has the two exact local block identities in
    Federer 4.2.29, p. 435, with positive coefficients when
    the chain is positive on U. *)
Theorem federer_4_2_29_local_decomposition m (T : C m) (hT : Rep m T) a :
  Hol m T -> U a -> @holomorphic_chain_local_block_decomposition R h2 n m W U
  hW T hT a.
Proof.
move=> hHol ha; have [hU [hUW [hTR [hBd hDep]]]] := hHol.
have hUR : pre U `<=` pre W by move=> x hx; exact: (@hUW (unpair x) hx).
case: (pselect (Z m T a))=> haS; last first.
- have [F [hF eF]] := @holomorphic_chain_support_relative_closed R n h2 W hW
  (p m) T.
  pose V := U `\` F.
  have hV : @open CT V := openI hU (closed_openC hF).
  have haV : V a.
    split=> // hFa; apply: haS; rewrite eF; split=> //; exact: (@hUW a ha).
  have hVU : V `<=` U by move=> b [].
  have hVP : pre V `<=` pre W by move=> x hx; exact: (@hUR x hx.1).
  apply: (@decomposition_without_support R h2 n m W U hW T hT a V hV hVP haV
  hVU).
  move=> x [hxS hxV].
  have hZ : Z m T (unpair x).
    have hInv : cancel unpair pair := @complex_from_real_coordinatesK R n.
    by change (spt m T (pair (unpair x))); rewrite hInv.
  by move: hZ; rewrite eF; case=> _; exact hxV.2.
have hmn : (m <= n)%N.
  case: (leqP m n)=> // hnm.
  have hDegree : (n+n < p m)%N.
    have hLe : (n+n <= n+m)%N by rewrite leq_add2l; exact: ltnW hnm.
    have hLt : (n+m < m+m)%N by rewrite ltn_add2r.
    exact: leq_ltn_trans hLe hLt.
  have e := @current_above_dimension R h2 (n+n) (p m) hDegree (pre W) hW T.
  exfalso.
  exact: (@current_empty_support_iff_zero R h2 (n+n) (p m)
    (pre W) hW T).2 e (pair a) haS.
move: m T hT hHol hTR hBd hDep haS hmn=> [|j] T hT hHol hTR hBd hDep haS hmn.
- have [V [Q [hQ [k [hV [haV [hVU [hBlock [hPos [hRect [hSup [_ [hVar
  hEq]]]]]]]]]]]]] :=
    @holomorphic_chain_local_point_block R h2 n W U hW T a hHol ha.
  pose I := [the finType of 'I_1].
  have hVP : pre V `<=` pre W by move=> x hx; exact: hUR x (@hVU (unpair x) hx).
  apply: (@decomposition_from_disjoint_blocks R h2 n 0%N W U hW T hT a
    V hV hVP I (fun _ => Q) (fun _ => hQ)
    (fun _ => k) (fun _ => [set pair a]) set0 haV hVU).
  + by move=> i l x _ _; rewrite (ord1 i) (ord1 l).
  + move=> i; split=> //; split=> //; split.
    * apply: closed_borel_set; apply: accessible_closed_set1.
      exact: hausdorff_accessible (@metric_hausdorff R XT).
    split; last by split.
    have hCan : cancel pair unpair := @complex_real_coordinatesK R n.
    move=> x; change (x = pair a -> V (unpair x)).
    by move=> ->; rewrite hCan.
  + exact: measure_empty (@hausdorff_measure_is_measure R XT 0%N).
  + by move=> i l; rewrite (ord1 i) (ord1 l)=> hneq; case: (hneq (erefl _)).
  by rewrite big_ord_recl big_ord0 addr0.
have [V [I [Q [hQ [B [E [hV [haV [hVU [hDisj [hData [hNull [hSep
  hAll]]]]]]]]]]]]] :=
  @holomorphic_chain_local_block_hull R h2 n j W U hW (Z j.+1 T) a hmn hU hUW
  ha haS (hDep a ha haS).
have [k hEq] := @hAll T hTR hBd (fun x hx => hx.1).
have hVP : pre V `<=` pre W by move=> x hx; exact: hUR x (@hVU (unpair x) hx).
apply: (@decomposition_from_disjoint_blocks R h2 n j.+1 W U hW T hT a V hV
  hVP I Q hQ k B E
  haV hVU hDisj _ hNull hSep hEq).
by move=> i; have [hBl [hP [_ hRest]]] := hData i; split=> //; split.
Qed.

(** Source for [federer_4_2_29]: the open patches with
    original block decompositions cover U in Federer
    4.2.29, p. 435. Local rectifiability supplies the
    integration representation of the current. *)
Corollary federer_4_2_29 m (T : C m) : Hol m T ->
  exists hT : Rep m T, forall a, U a ->
    @holomorphic_chain_local_block_decomposition R h2 n m W U hW T hT a.
Proof.
move=> hHol.
have hT := @locally_rectifiable_current_representable R h2 (n+n) (p m)
  (pre W) hW T hHol.2.2.1.
exists hT=> a ha.
exact: (@federer_4_2_29_local_decomposition m T hT a hHol ha).
Qed.
End HolomorphicChainLocalDecompositionTheorem.
