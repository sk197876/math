(** Giusti (2003), Theorem 2.10, p. 54.
    Calderon–Zygmund decomposition of a nonnegative integrable
    function on a Euclidean cube in coordinates parallel to its faces. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureSubsetIntegral RealSubsetIntegralGraph SummableRealFunctionUP.
From Giusti2003 Require Import CalderonZygmundStopping CalderonZygmundCubes
  CalderonZygmundCubeVolume CalderonZygmundCellMeans CalderonZygmundDifferentiation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Decomposition.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation I := {ffun 'I_n -> nat}.
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variables (corner : R_n R n) (side : R).
Hypothesis hSide : 0 < side.
Local Notation C := (giusti_calderon_zygmund_cube corner side).
Local Notation Q := (giusti_calderon_zygmund_domain corner side).
Variable g : E -> R.
Hypotheses (hG : is_measure_summable Leb (real_total_integrand g))
  (hg : forall x, 0 <= g x).
Local Notation mean A := (giusti_calderon_zygmund_mean Leb g A).

Lemma giusti_2_10_valid_root (i : I) :
  (forall j, (i j < 1)%N) -> C 0 i = Q.
Proof.
move=> hi; apply/seteqP; split=> x.
- exact: (@giusti_calderon_zygmund_cube_within R n corner side hSide 0 i x).
move=> hx; split; first exact hi.
move=> j.
have hz : i j = 0%N by apply/eqP; have := hi j; rewrite ltnS leqn0.
by rewrite /giusti_calderon_zygmund_side hz expn0 ?divr1 ?natr0 ?mul0r ?addr0 ?mul1r.
Qed.

Lemma giusti_2_10_domain_measurable : measure_measurable Leb Q.
Proof.
pose i : I := [ffun _ => 0%N].
have hI j : (i j < 1)%N by rewrite /i ffunE.
rewrite -(giusti_2_10_valid_root hI).
exact: (@giusti_2_10_cell_measurable R n corner side hSide 0 i).
Qed.

Lemma giusti_2_10_empty_mean : mean set0 = 0.
Proof. by rewrite /giusti_calderon_zygmund_mean (measure_empty hLeb) /= invr0 mulr0. Qed.

Theorem giusti_2_10_calderon_zygmund (level : R) :
  mean Q <= level ->
  exists finals : set (nat*I),
    countable finals /\
    (forall node, finals node -> measure_measurable Leb (C node.1 node.2) /\
      C node.1 node.2 `<=` Q /\ level < mean (C node.1 node.2) <= (2:R)^+n*level) /\
    (forall i j x, finals i -> finals j -> C i.1 i.2 x -> C j.1 j.2 x -> i = j) /\
    measure_almost_everywhere Leb [set x |
      Q x -> ~ (\bigcup_(node in finals) C node.1 node.2) x -> g x <= level].
Proof.
move=> hL.
have hNonneg : 0 <= mean Q.
  apply: divr_ge0.
  - exact: (@giusti_2_10_integral_nonnegative R E Leb hLeb g hG hg Q giusti_2_10_domain_measurable).
  exact: (fine_ge0 (measure_nonnegative hLeb Q)).
have hRoot i : mean (C 0 i) <= level.
  case: (pselect (forall j, (i j < 1)%N))=> hI.
  - by rewrite (giusti_2_10_valid_root hI).
  have hEmpty : C 0 i = set0.
    by apply: giusti_2_10_invalid_cell_empty.
  rewrite hEmpty giusti_2_10_empty_mean.
  exact: le_trans hNonneg hL.
have hRatio : 0 <= (2:R)^+n by rewrite exprn_ge0 ?ler0n.
have [F [hCount [hF [hDisj hCover]]]] :=
  @giusti_2_10_tree_decomposition R E [the countType of I] Leb hLeb Q C
  (@giusti_calderon_zygmund_parent n)
  (@giusti_calderon_zygmund_cube_within R n corner side hSide)
  (@giusti_calderon_zygmund_cube_parent R n corner side hSide)
  (@giusti_calderon_zygmund_cube_disjoint R n corner side hSide)
  (@giusti_calderon_zygmund_cube_cover R n corner side hSide)
  (fun k i => mean (C k i)) level ((2:R)^+n) hRoot hRatio
  (@giusti_2_10_child_mean R n corner side hSide g hG hg)
  g (@giusti_2_10_dyadic_means_converge R n corner side hSide g hG hg).
exists F; split=> //; split; last by split.
move=> node hNode; split; last exact: hF.
exact: (@giusti_2_10_cell_measurable R n corner side hSide node.1 node.2).
Qed.
End Decomposition.

Section LocalDecomposition.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation I := {ffun 'I_n -> nat}.
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variables (corner : R_n R n) (side : R).
Hypothesis hSide : 0 < side.
Local Notation C := (giusti_calderon_zygmund_cube corner side).
Local Notation Q := (giusti_calderon_zygmund_domain corner side).
Variable g : E -> R.
Local Notation mean u A := (giusti_calderon_zygmund_mean Leb u A).

Theorem giusti_2_10_calderon_zygmund_on_cube (level : R) :
  (forall x, Q x -> 0 <= g x) ->
  (exists b : R, is_measure_subset_integral Leb Q (real_total_integrand g) b%:E) ->
  mean g Q <= level ->
  exists finals : set (nat*I),
    countable finals /\
    (forall node, finals node -> measure_measurable Leb (C node.1 node.2) /\
      C node.1 node.2 `<=` Q /\ level < mean g (C node.1 node.2) <= (2:R)^+n*level) /\
    (forall i j x, finals i -> finals j -> C i.1 i.2 x -> C j.1 j.2 x -> i = j) /\
    measure_almost_everywhere Leb [set x |
      Q x -> ~ (\bigcup_(node in finals) C node.1 node.2) x -> g x <= level].
Proof.
move=> hg [b hb] hL.
pose u := giusti_calderon_zygmund_cutoff g Q.
have hu x : 0 <= u x.
  case: (pselect (Q x))=> hx.
  - rewrite /u giusti_2_10_cutoff_on //; exact: hg.
  by rewrite /u giusti_2_10_cutoff_off.
have hU : is_measure_summable Leb (real_total_integrand u).
  exists b.
  exact: ((@real_subset_integral_total R E Leb Q g u b%:E
    (fun x => @giusti_2_10_cutoff_on R E g Q x)
    (fun x => @giusti_2_10_cutoff_off R E g Q x)).1 hb).
have hEq A : A `<=` Q -> mean u A = mean g A.
  move=> hAQ.
  have e : giusti_calderon_zygmund_cutoff u A = giusti_calderon_zygmund_cutoff g A.
    apply: funext=> x; case: (pselect (A x))=> hx.
    - by rewrite !giusti_2_10_cutoff_on // /u giusti_2_10_cutoff_on //; exact: hAQ.
    by rewrite !giusti_2_10_cutoff_off.
  by rewrite /giusti_calderon_zygmund_mean /giusti_calderon_zygmund_integral e.
have hBound : mean u Q <= level by rewrite (hEq Q (fun _ hx => hx)).
have [F [hCount [hF [hDisj hCover]]]] :=
  @giusti_2_10_calderon_zygmund R n corner side hSide u hU hu level hBound.
exists F; split=> //; split; last split=> //.
- move=> i hi; have [hM [hSub hN]] := hF i hi.
  split=> //; split=> //.
  by rewrite -(hEq (C i.1 i.2) hSub).
apply: (measure_almost_everywhere_mono hLeb _ hCover)=> x hx hX hn.
by rewrite -(@giusti_2_10_cutoff_on R E g Q x hX); exact: hx.
Qed.
End LocalDecomposition.
