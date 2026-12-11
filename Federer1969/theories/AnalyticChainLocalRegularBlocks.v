(** Federer (1969), 4.2.28, p. 434. Construct the compact
    block currents on a smaller ball in one isolated regular
    stratum, and obtain their signed integer coefficients. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  FunctionalAnalyticSubmanifoldUP FunctionalAnalyticContainment
  FunctionalAnalyticOpenRestriction FunctionalAnalyticManifold
  EuclideanSubmanifoldComponents AnalyticSubmanifoldUP
  CurrentSpaces CurrentBoundary CurrentCoefficientNorms
  IntegralCurrentClassesUP
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  AnalyticChainUP AnalyticChainOrientationField
  AnalyticChainBlockOrientation AnalyticChainBlockCurrent
  AnalyticChainCompactBlockUP AnalyticChainLocalBallBlocks
  AnalyticChainLocalIntegerCoefficient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticLocalRegularBlocks.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation part := (@connected_component XT).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation CT := (@current_space R h2 n W hW m).
Local Notation spt := (@current_support R h2 n W hW m).
Local Notation sptB T := (@current_support R h2 n W hW j
  (@current_boundary R h2 n j W hW T)).
Local Notation Rect := (@is_rectifiable_current R h2 n W hW m).
Local Notation Block := (@is_analytic_compact_block R h2 n m W hW).
Variables (U S O : set X) (a : X) (r : R).
Local Notation A := ([set x : X | NX (x - a) < r]).
Local Notation K := ([set x : X | NX (x - a) <= r]).
Variable T : CT.

(** Source for [analytic_chain_local_regular_blocks]:
    each of the finitely many components of the regular
    stratum on the smaller ball contributes its original
    orientation current with the integer of 4.2.27. *)
Theorem analytic_chain_local_regular_blocks :
  @is_functional_analytic_submanifold R n m U S ->
  U `<=` W -> 0 < r -> @open XT A -> K `<=` U ->
  @open XT O -> S `<=` O -> (spt T `&` O) `<=` S ->
  sptB T `<=` W `\` S ->
  @is_locally_integral_flat_current R h2 n W hW m T ->
  exists (I : finType) (C : I -> set X) (P : I -> CT) (k : I -> int),
    (forall i j x, C i x -> C j x -> i = j) /\
    (S `&` A) = (\bigcup_i C i) /\
    (forall i, Block (P i) /\ Rect (P i) /\
      spt (P i) `<=` @closure XT (C i) /\
      ((S `&` A) `&` @closure XT (C i)) `<=` C i /\
      spt (T - (k i)%:~R *: P i) `<=` W `\` C i).
Proof.
move=> hSU hUW hr hA hKU hO hSO hSupport hBoundary hLocal.
have [f [g hP]] := (@functional_analytic_presentation_exists R n m U S).1 hSU.
pose h := @analytic_chain_sphere_cut R n a r.
pose S' := [set x | S x /\ h x <> 0].
pose B := S `&` A.
have hAU x (hx : A x) : U x := @hKU x (ltW hx).
have [hP' [I [b [hb [eC [hDisj [hC eCover]]]]]]] :=
  @analytic_chain_local_ball_blocks R n m a r hr U S f g hP hKU.
have hS' := (@functional_analytic_presentation_exists R n m U S').2
  (ex_intro _ f (ex_intro _ (fun x => g x * h x) hP')).
have hB : @is_functional_analytic_submanifold R n m A B.
  rewrite /B setIC; exact: functional_analytic_open_restriction hSU hA hAU.
have hMan := analytic_submanifold_class_one
  (functional_analytic_submanifold_analytic hB).
pose OA := O `&` A.
have hOA : @open XT OA := openI hO hA.
have hOAW : OA `<=` W by move=> x [_ hx]; exact: (@hUW x (hAU x hx)).
have hBOA : B `<=` OA by move=> x [hxS hxA]; split=> //; exact: (@hSO x hxS).
have hSuppOA : (spt T `&` OA) `<=` B.
  by move=> x [hxT [hxO hxA]]; split=> //; exact: (@hSupport x (conj hxT hxO)).
have hBdB : sptB T `<=` W `\` B.
  move=> x hx; have [hxW hnS] := @hBoundary x hx.
  by split=> //; move=> [hxS _]; exact: hnS hxS.
have hCoeff b0 C (e : C = part B b0) (P : CT)
    (zeta : set_type (C : set XT) -> VT) :
    @is_submanifold_orienting_field R h2 n m C zeta ->
    @is_submanifold_orientation_current R h2 n m W hW C zeta P ->
    exists k : int, spt (T - k%:~R *: P) `<=` W `\` C.
  move: zeta; rewrite e=> zeta hOrient hAct.
  exact: (@analytic_chain_local_integer_coefficient R h2 n j W hW B OA b0
    hOA hOAW hBOA hMan zeta hOrient T P hLocal hAct hSuppOA hBdB).
have [D hD] := @analytic_block_presentation_differentials
  R n m U S' f (fun x => g x * h x) hP'.
have hPiece i : exists P : CT, exists k : int,
    let C := part S' (b i) in
    Block P /\ Rect P /\ spt P `<=` @closure XT C /\
    (B `&` @closure XT C) `<=` C /\
    spt (T - k%:~R *: P) `<=` W `\` C.
  have hb' : S' (b i).
    have [hbs hba] := hb i.
    split; first exact hbs.
    have hp : 0 < h (b i) :=
      (@analytic_chain_sphere_cut_positive R n a r hr (b i)).2 hba.
    move=> e; by rewrite e ltxx in hp.
  have [hCompact [hClU hRel]] := hC i.
  have [P [hAct [hRect [_ [_ [_ [hSpt _]]]]]]] :=
    @analytic_block_compact_orientation_current R h2 n j W hW U S' (b i)
      f (fun x => g x * h x) hP' hb' hUW hCompact hClU hP'.1 D hD.
  have hZeta := @analytic_block_component_orienting R n m h2 U S' (b i)
      f (fun x => g x * h x) hP' hP'.1 D (ltn0Sn j) hD.
  have [k hk] := hCoeff (b i) _ (eC i) P _ hZeta hAct.
  exists P, k; split; last by do 3 (split=> //).
  exists U, S', (b i), f, (fun x => g x * h x), hP'.
  split=> //; split=> //; split=> //; split=> //.
  exists D, 1; split=> //; split; first by left.
  have eField : (fun x : set_type (part S' (b i) : set XT) =>
      (1 : R) *: @analytic_block_field R h2 n m hP'.1 D (part S' (b i)) x) =
      @analytic_block_field R h2 n m hP'.1 D (part S' (b i)).
    by apply: funext=> x; rewrite scale1r.
  by rewrite eField.
have [P hPick] := choice hPiece.
have [k hk] := choice hPick.
exists I, (fun i => part S' (b i)), P, k.
by split=> //; split=> //; move=> i; exact: hk i.
Qed.
End AnalyticLocalRegularBlocks.
