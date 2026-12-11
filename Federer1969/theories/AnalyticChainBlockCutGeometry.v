(** Federer (1969), 4.2.28, p. 433. Cutting a block by the
    positive locus of an analytic function gives finitely
    many original connected blocks, with the same defining
    equations and therefore the same exterior orientation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp finmap
  cardinality classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  NormBoundedLinearTopology NormClassZeroPositiveLocus NormRegularity
  NormAnalyticUP NormAnalyticLocal NormAnalyticOperations NormAnalyticConstant
  NormAnalyticScalarProducts FunctionalAnalyticSubmanifoldUP
  FunctionalAnalyticDifference FunctionalAnalyticContainment
  SetGermUP SetGermSealed AnalyticVarietyGermUP
  AnalyticDifferenceLocalComponents CompactLocalComponentFiniteness
  AnalyticChainOrientationField.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainBlockCutGeometry.
Variable R : realType.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (Topological.clone (real_norm_metric_space hNX) _).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation Analytic U := (@norm_analytic R X R^o NX NS hNX hNS U).
Local Notation Presentation := (@is_functional_analytic_presentation R n m).
Local Notation part := (@connected_component XT).

(** Source for [analytic_block_presentation_nonzero_cut]: the
    extra analytic cut in Federer 4.2.28, p. 433 changes only
    the cutoff function to g*h, as in 3.4.8(11), pp. 334–335. *)
Lemma analytic_block_presentation_nonzero_cut (U S : set X)
    (f : 'I_(n - m) -> X -> R) (g h : X -> R) :
  Presentation U S f g -> Analytic U h ->
  Presentation U [set x | S x /\ h x <> 0] f (fun x => g x * h x).
Proof.
move=> [hmn [hU [hF [hG [hEq hDiff]]]]] hH.
split; first exact hmn.
split; first exact hU.
split; first exact hF.
split; first exact: norm_analytic_scalar_product hG hH.
split; last by move=> x [hx _]; exact: hDiff x hx.
move=> x; split.
- move=> [/hEq [hx [hf hg]] hh]; split; first exact hx.
  split; first exact hf.
  apply/eqP; rewrite mulf_eq0; apply/negP=> /orP [/eqP e|/eqP e].
  + exact: hg e.
  + exact: hh e.
move=> [hx [hf hgh]]; split.
- apply/hEq; split=> //; split=> // e; apply: hgh.
  by rewrite e mul0r.
move=> e; apply: hgh.
by rewrite e mulr0.
Qed.

(** Source for [analytic_block_compact_component_finiteness]:
    the component finiteness of 3.4.8(11) used in Federer
    4.2.28, p. 433 on the compact closure of a block. *)
Lemma analytic_block_compact_component_finiteness (U S K : set X) :
  @is_functional_analytic_submanifold R n m U S ->
  @compact XT K -> K `<=` U -> finite_set (part S @` (S `&` K)).
Proof.
move=> hS hK hKU.
have [H [Z [hH [hZ eS]]]] := functional_analytic_difference hS.
rewrite eS.
apply: (@compact_local_component_finiteness XT (H `\` Z) K hK) => a ha.
have hHGerm : @is_analytic_variety_germ R X NX hNX a (@set_germ XT a H)
  by exists U, H; split; [exact: hKU a ha | split].
have hZGerm : @is_analytic_variety_germ R X NX hNX a (@set_germ XT a Z)
  by exists U, Z; split; [exact: hKU a ha | split].
exact: (@analytic_difference_local_components R n H Z a hHGerm hZGerm).
Qed.

(** Source for [analytic_block_connected_positive_cut]: the sign
    of the nonvanishing analytic cut is fixed on each original
    component, as used in Federer 4.2.28, p. 433. *)
Lemma analytic_block_connected_positive_cut (U C : set X)
    (h : X -> R) a :
  (forall x, U x -> norm_domain_interior NX U x) -> Analytic U h ->
  @connected XT C -> C `<=` U -> C a -> 0 < h a ->
  (forall x, C x -> h x <> 0) -> forall x, C x -> 0 < h x.
Proof.
move=> hU hH hConn hCU ha hPos hNZ.
pose P := [set x | U x /\ 0 < h x].
pose N := [set x | U x /\ 0 < 0 - h x].
have hOpen k : Analytic U k -> @open XT [set x | U x /\ 0 < k x].
  move=> hk; rewrite openE=> x [hx hpx].
  apply: (@norm_domain_interior_neighbourhood R X NX hNX _ x).1.
  exact: (@norm_class_zero_positive_locus_interior R X NX hNX U k
    (norm_class_continuous (norm_analytic_class_all_orders hk 0%N))
    x hx hpx).
have hP : @open XT P := hOpen h hH.
have hN : @open XT N.
  apply: hOpen.
  apply: norm_analytic_subtract; last exact hH.
  exact: (@norm_constant_analytic R X R^o NX NS hNX hNS U hU 0).
have ePN : C `&` P = C `&` ~` N.
  apply/seteqP; split=> x.
  - move=> [hx [_ hp]]; split; first exact hx.
    move=> [_ hn]; rewrite sub0r oppr_gt0 in hn.
    by have := lt_trans hp hn; rewrite ltxx.
  move=> [hx hn]; split; first exact hx.
  split; first exact: hCU x hx.
  case: (ltP 0 (h x)) => // hLe.
  exfalso; apply: hn; split; first exact: hCU x hx.
  have hNe : h x != 0 by apply/eqP; exact: hNZ x hx.
  by rewrite sub0r oppr_gt0 lt_neqAle hNe hLe.
have eC : C `&` P = C.
  apply: (hConn (C `&` P)).
  - exists a; split; first exact ha.
    by split; first exact: hCU a ha.
  - by exists P.
  exists (~` N); [exact: open_closedC hN | exact ePN].
move=> x hx.
have hxP : (C `&` P) x by rewrite eC.
exact hxP.2.2.
Qed.

(** Source for [analytic_block_positive_cut_components]: the
    positive locus on the original block is a finite disjoint
    union of analytic blocks in Federer 4.2.28, p. 433. *)
Theorem analytic_block_positive_cut_components (U S : set X) a
    (f : 'I_(n - m) -> X -> R) (g h : X -> R) :
  Presentation U S f g -> S a -> Analytic U h ->
  let B := part S a in
  let C := @closure XT B in
  @compact XT C -> C `<=` U ->
  let S' := [set x | S x /\ h x <> 0] in
  let P := [set x | B x /\ 0 < h x] in
  Presentation U S' f (fun x => g x * h x) /\
  exists (J : finType) (b : J -> X),
    [ /\ (forall i, P (b i)), (forall i, part S' (b i) `<=` P),
      (forall i j x, part S' (b i) x -> part S' (b j) x -> i = j) &
      P = \bigcup_(i : J) part S' (b i) ].
Proof.
move=> hP ha hH B C hC hCU S' P.
have hS1 := @analytic_block_presentation_nonzero_cut U S f g h hP hH.
split; first exact hS1.
have hS' := (@functional_analytic_presentation_exists R n m U S').2
  (ex_intro _ f (ex_intro _ (fun x => g x * h x) hS1)).
have hCS := @analytic_block_compact_component_finiteness U S' C hS' hC hCU.
have hSubP : P `<=` S' `&` C.
  move=> x [hxB hxPos]; split; last exact: subset_closure hxB.
  split; first exact: (@connected_component_sub XT S a x hxB).
  move=> e; by rewrite e ltxx in hxPos.
pose F := part S' @` P.
have hFin : finite_set F.
  apply: sub_finite_set _ hCS.
  by move=> Q [x hx <-]; exists x; [exact: hSubP x hx |].
have hCompP x : P x -> part S' x `<=` P.
  move=> hx.
  have hxS' : S' x := (hSubP x hx).1.
  have hxC : part S' x x := connected_component_refl hxS'.
  have hSIncl : part S' x `<=` S.
    move=> y hy; exact: (@connected_component_sub XT S' x y hy).1.
  have hConnected : @connected XT (part S' x) := @component_connected XT S' x.
  have hToB : part S' x `<=` B.
    rewrite /B (same_connected_component hx.1).
    exact: (@connected_component_max XT S (part S' x) x hxC hSIncl hConnected).
  have hU' : part S' x `<=` U.
    move=> y hy; apply: hCU; exact: subset_closure (hToB y hy).
  have hUOpen y : U y -> norm_domain_interior NX U y
    := @analytic_block_open_interior R n m U S f g hP y.
  have hNonzero y : part S' x y -> h y <> 0.
    move=> hy; exact: (@connected_component_sub XT S' x y hy).2.
  have hPositive := @analytic_block_connected_positive_cut U (part S' x)
    h x hUOpen hH hConnected hU' hxC hx.2 hNonzero.
  by move=> y hy; split; [exact: hToB y hy | exact: hPositive y hy].
have [F' eF] := finite_fsetP.1 hFin.
have hCentre (i : F') : exists x, P x /\ val i = part S' x.
  have hFi : F (val i) by rewrite eF; exact: valP i.
  by move: hFi => [x hx <-]; exists x.
have [b hB] := choice hCentre.
exists (F' : finType), b; constructor.
- by move=> i; exact: (hB i).1.
- by move=> i; apply: hCompP; exact: (hB i).1.
- move=> i j x hi hj; apply: val_inj.
  by rewrite (hB i).2 (hB j).2 (same_connected_component hi)
    (same_connected_component hj).
apply/seteqP; split.
- move=> x hx.
  have hxF : F (part S' x) by exists x.
  have hxF' : part S' x \in F' by move: hxF; rewrite eF.
  pose i : F' := [` hxF']%fset.
  exists i; first exact: Logic.I.
  have e : part S' x = part S' (b i) := (hB i).2.
  rewrite -e; exact: connected_component_refl (hSubP x hx).1.
move=> x [i _ hi]; exact: hCompP (hB i).1 x hi.
Qed.
End AnalyticChainBlockCutGeometry.
