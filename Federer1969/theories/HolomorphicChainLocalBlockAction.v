(** Federer (1969), 4.2.29, p. 435. The local sum of
    original positive holomorphic block currents has the
    exact action of the given chain on the common ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  NormDifferentialUP HolomorphicCoordinateNorm ComplexNormUP
  StandardHermitianCoordinates
  ComplexEuclideanCoordinates HolomorphicSetLocalDepth
  FunctionalHolomorphicSubmanifoldUP
  FunctionalHolomorphicContainment
  HolomorphicSubmanifoldRealCoordinates AnalyticSubmanifoldUP
  EuclideanSubmanifoldUP
  EuclideanSubmanifoldComponents SubmanifoldBorel
  ConnectedComponentRelativeClosure
  HausdorffMeasure HausdorffDimensionDrop InnerOwnNormTopology TopologicalBorel
  MeasureRestriction MeasureAlmostBasic
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry CurrentBoundary
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  IntegralCurrentClassesUP
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP HolomorphicChainUP
  HolomorphicChainBlockPreparation HolomorphicStratumBlockFamily
  HolomorphicStratumDescent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicChainLocalBlockAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := (j.+1).
Local Notation p := (j.+1+j.+1)%N.
Local Notation q := (j+j.+1)%N.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation X := (R_n R (n+n)).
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
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm
  R h2 (n+n) p)).
Local Notation C := (@current_space R h2 (n+n) (pre W) hW p).
Local Notation spt := (@current_support R h2 (n+n) (pre W) hW p).
Local Notation sptB Q := (@current_support R h2 (n+n) (pre W) hW q
  (@current_boundary R h2 (n+n) q (pre W) hW Q)).
Local Notation Hol T := (@is_holomorphic_chain R n h2 W hW U m T).
Local Notation Z T := (@holomorphic_chain_complex_support R n h2 W hW p T).
Local Notation Rect := (@is_locally_rectifiable_current R h2 (n+n) (pre W) hW
  p).
Local Notation Rep := (@is_integration_representable_current R h2 (n+n) p
  (pre W) hW).
Local Notation Bl V Q := (@is_positive_holomorphic_block R h2 n m W hW V Q).
Local Notation Pos V Q := (@is_holomorphic_chain_positive R n h2 W hW V m Q).
Local Notation BdFree V Q := (@holomorphic_chain_boundary_free R n h2 W hW V
  p Q).
Local Notation origin B z := (@is_submanifold_orienting_field R h2 (n+n) p B z).
Local Notation action B z P := (@is_submanifold_orientation_current
  R h2 (n+n) p (pre W) hW B z P).
Local Notation var Q hQ := (@CurrentOpenAmbientVariation.value
  R h2 (n+n) p (pre W) hW Q hQ).

(** Source for [holomorphic_chain_local_block_hull]: the
    first local identity in Federer 4.2.29, p. 435, in its
    equivalent open support form, with exact measures of
    the original positive block currents. The same chosen
    blocks work for all chains carried by the original hull. *)
Theorem holomorphic_chain_local_block_hull (Z0 : set CX) a :
  (m <= n)%N -> @open CT U -> U `<=` W -> U a -> Z0 a ->
  (@holomorphic_set_local_depth R n Z0 a <= m)%N ->
  exists (V : set CX) (I : finType) (Q : I -> C) (hQ : forall i, Rep (Q i))
      (B : I -> set X) (E : set X),
    @open CT V /\ V a /\ V `<=` U /\
    (forall i l x, B i x -> B l x -> i = l) /\
    (forall i, Bl V (Q i) /\ Pos V (Q i) /\ Rect (Q i) /\
      @borel_set XT (B i) /\ B i `<=` pre V /\ spt (Q i) `<=` @closure XT (B
  i) /\
      var (Q i) (hQ i) = measure_restrict (HM p) (B i)) /\
    HM p E = 0%E /\
    (forall i l, i <> l -> B i `&` @closure XT (B l) `<=` E) /\
    forall T : C, Rect T -> BdFree U T -> Z T `&` U `<=` Z0 ->
      exists k : I -> int,
        spt (T - \sum_i (k i)%:~R *: Q i) `<=` (pre W) `\` (pre V).
Proof.
move=> hmn hU hUW ha hSpt hDepth.
have [V [N [S [d [G [hV [haV [hVU [hCover [hDisj hLaw]]]]]]]]]] :=
  @holomorphic_chain_block_preparation R n m U Z0 a hU ha hSpt hDepth.
have hVW := subset_trans hVU hUW.
pose Sreal i := pre (S i).
pose regular i := d i == m.
pose J := [the finType of {i : 'I_N | regular i}].
have hTop (i : J) : @is_functional_holomorphic_submanifold R n m V (S (val i)).
  have h := (hLaw (val i)).2.1.
  have e : d (val i) = m := elimT eqP (valP i).
  by rewrite e in h.
have hMan (i : J) : @is_euclidean_submanifold R (n+n) p 1%N (Sreal (val i)) :=
  analytic_submanifold_class_one
  (@functional_holomorphic_paired_real_coordinates
    R n m V (S (val i)) (hTop i)).
pose Data (i : J) := { F : finType & { b : F -> X &
  { z : (forall w : F, set_type ((@connected_component XT
    (Sreal (val i)) (b w)) : set XT) -> VT) &
  { P : F -> C & forall w, Rep (P w) } } } }%type.
pose getF (i : J) (e : Data i) := projT1 e.
pose getB (i : J) (e : Data i) := projT1 (projT2 e).
pose getZ (i : J) (e : Data i) := projT1 (projT2 (projT2 e)).
pose getP (i : J) (e : Data i) := projT1 (projT2 (projT2 (projT2 e))).
pose getRep (i : J) (e : Data i) := projT2 (projT2 (projT2 (projT2 e))).
have hFamily (i : J) : exists e : Data i,
    let F := @getF i e in let b := @getB i e in let z := @getZ i e in
    let P := @getP i e in let hP := @getRep i e in
    (forall w, Sreal (val i) (b w)) /\
    (forall u v x, @connected_component XT (Sreal (val i)) (b u) x ->
      @connected_component XT (Sreal (val i)) (b v) x -> u = v) /\
    Sreal (val i) = (\bigcup_w @connected_component XT (Sreal (val i)) (b w)) /\
    forall w, let B := @connected_component XT (Sreal (val i)) (b w) in
      Bl V (P w) /\ Pos V (P w) /\ origin B (@z w) /\ action B (@z w) (P w) /\
      Rect (P w) /\ spt (P w) `<=` @closure XT B /\ BdFree V (P w) /\
      var (P w) (hP w) = measure_restrict (HM p) B.
  have [_ [_ [hFin [hMass [hFront [_ [hNull _]]]]]]] := hLaw (val i).
  have hMassN : (HM p (Sreal (val i)) < +oo)%E by rewrite
  inner_own_norm_hausdorff.
  have [F [b [z [P [hP hWit]]]]] :=
  @holomorphic_stratum_positive_block_family R h2 n m W hW V
    (S (val i)) hVW (hTop i) (G (val i)) hMassN hFront hNull hFin.
  exists (existT _ F (existT _ b (existT _ z (existT _ P hP)))); exact hWit.
have [chosen hPieces] := @holomorphic_indexed_witnesses J Data _ hFamily.
pose F (i : J) := @getF i (chosen i).
pose b (i : J) := @getB i (chosen i).
pose z (i : J) := @getZ i (chosen i).
pose P (i : J) := @getP i (chosen i).
pose hP (i : J) := @getRep i (chosen i).
pose I := [the finType of {i : J & F i}].
pose B (w : I) := @connected_component XT (Sreal (val (tag w))) (b (tag w)
  (tagged w)).
pose Q (w : I) := P (tag w) (tagged w).
pose hQ (w : I) := hP (tag w) (tagged w).
have hVReal := @holomorphic_chain_real_domain_open R n V hV.
have hVRW : pre V `<=` pre W by move=> x hx; exact: (@hVW (unpair x) hx).
have hSInside i : Sreal i `<=` pre V.
  move=> x hx; exact: (@functional_holomorphic_domain_containment R n (d i) V
  (S i)
    (hLaw i).2.1 (unpair x) hx).
have hInv : cancel unpair pair := @complex_from_real_coordinatesK R n.
have hFront i : pre V `&` @closure XT (Sreal i) `<=`
    Sreal i `|` (\bigcup_(l in [set l : 'I_N | (l<i)%N]) Sreal l).
  move=> x hx.
  have [hxS | hxG] := (hLaw i).2.2.2.2.1 x hx; first by left.
  right; exact: (hLaw i).2.2.2.2.2.1 x hxG.
have hSmall i : ~~ regular i -> @hausdorff_measure R XI p (Sreal i) = 0%E.
  move=> hi; apply: (hLaw i).2.2.2.2.2.2.2.
  by rewrite ltn_neqAle hi (hLaw i).1.
have hPB i w : origin (@connected_component XT (Sreal (val i)) (b i w)) (@z i
  w) /\
    action (@connected_component XT (Sreal (val i)) (b i w)) (@z i w) (P i w) /\
    Rect (P i w) /\ spt (P i w) `<=` @closure XT
      (@connected_component XT (Sreal (val i)) (b i w)) /\
    sptB (P i w) `<=` pre W `\` pre V.
  have [_ [_ [hZ [hA [hR [hSP [hBd _]]]]]]] := (hPieces i).2.2.2 w.
  do 4 (split=> //).
  by move=> x hx; split; first exact hx.1; move=> hv; exact: hBd x hv hx.
have hBapart u v x : B u x -> B v x -> u = v.
  move=> hu hv.
  have hu' := @connected_component_sub XT (Sreal (val (tag u))) (b (tag u)
  (tagged u)) x hu.
  have hv' := @connected_component_sub XT (Sreal (val (tag v))) (b (tag v)
  (tagged v)) x hv.
  have et : tag u = tag v by apply: val_inj; exact: (@hDisj _ _ (unpair x)
  hu' hv').
  clear hu' hv'.
  move: hu hv; case: u v et=> i u [l v] /= e.
  case: l / e v=> v hu hv.
  by rewrite ((hPieces i).2.1 u v x hu hv).
have hBinside (w : I) : B w `<=` Sreal (val (tag w)) :=
  @connected_component_sub XT (Sreal (val (tag w))) (b (tag w) (tagged w)).
pose E := \bigcup_i G i.
have hNullE : HM p E = 0%E.
  rewrite inner_own_norm_hausdorff.
  apply: (@measure_null_countable_union R XI [the choiceType of 'I_N] _
    (@hausdorff_measure_is_measure R XI p) setT G (countableP _)).
  move=> i _.
  have hlt : (p.-1 < p)%N by rewrite addSn.
  apply: (@hausdorff_finite_mass_higher_degree_zero R XI p.-1 p (G i) hlt).
  by rewrite (hLaw i).2.2.2.2.2.2.1 lt0y.
have hSeparate (u v : I) : u <> v -> B u `&` @closure XT (B v) `<=` E.
  move=> hneq x [hxU hxV].
  have hxVo := @hSInside (val (tag u)) x (@hBinside u x hxU).
  have hCl := @closureS XT _ _ (hBinside v) x hxV.
  have [hxS | hxE] := (hLaw (val (tag v))).2.2.2.2.1 x (conj hxVo hCl).
  - have hV' := @connected_component_relative_closure XT (Sreal (val (tag v)))
      (b (tag v) (tagged v)) ((hPieces (tag v)).1 (tagged v)) x (conj hxS hxV).
    exact: False_ind _ (hneq (@hBapart u v x hxU hV')).
  by exists (val (tag v)).
exists V, I, Q, hQ, B, E; split=> //; split=> //; split=> //; split=> //.
split.
- move=> w.
  have [hB' [hPos [_ [_ [hR [hSup [_ hVar]]]]]]] :=
    (hPieces (tag w)).2.2.2 (tagged w).
  have hSub := @euclidean_submanifold_component R (n+n) p 1%N
    (Sreal (val (tag w))) (b (tag w) (tagged w)) (hMan (tag w)).
  have hBorel := (inner_own_norm_borel_iff hB (B w)).1
    (@euclidean_submanifold_borel R (n+n) p 1%N (B w) hSub).
  exact (conj hB' (conj hPos (conj hR (conj hBorel
    (conj (subset_trans (hBinside w) (hSInside (val (tag w)))) (conj hSup
  hVar)))))).
split=> //; split=> //.
move=> T hTR hTB hLocalSupport.
have hSupp : spt T `&` (pre V) `<=` \bigcup_(i in [set i : 'I_N | (i<N)%N])
  Sreal i.
  move=> x [hxT hxV].
  have hxZ : Z T (unpair x).
    by change (spt T (pair (unpair x))); rewrite hInv.
  have hxZ0 := @hLocalSupport (unpair x) (conj hxZ (@hVU _ hxV)).
  have [i _ hxI] := @hCover (unpair x) (conj hxZ0 hxV).
  by exists i; first exact: valP i.
have hTBV : sptB T `<=` pre W `\` pre V.
  by move=> x hx; split; first exact hx.1; move=> hv; exact: hTB x (@hVU _
  hv) hx.
exact (@holomorphic_descending_strata_comparison R h2 (n+n) q N
  (pre W) hW (pre V) hVReal hVRW (leq_add hmn hmn) Sreal hSInside
  (fun i l x hX hY => @hDisj i l (unpair x) hX hY) hFront regular hSmall
  F b z P hMan (fun i => (hPieces i).1) (fun i => (hPieces i).2.1)
  (fun i => (hPieces i).2.2.1) hPB T hTR hTBV hSupp).
Qed.
End HolomorphicChainLocalBlockAction.
