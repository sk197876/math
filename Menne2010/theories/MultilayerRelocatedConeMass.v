(** Menne (2010), proof of Lemma 3.11, p. 384. Each offset
    cone lies in the original unit ball. Translating its whole
    component preserves the weight of the union of those cones. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic MeasureFiniteAdditivity RadonMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds.
From Menne2010 Require Import MultilayerStatements MultilayerBallComponents MultilayerRelocatedComponents
  MultilayerTranslatedSum MultilayerMovingConeMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerRelocatedConeMass.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Variables (T : projection_grassmann R n k) (s d t : R).
Local Notation cone x z := (@menne_cone_part R k l T s x z t).
Local Notation B x := (@metric_open_ball R X x 1).

Lemma menne_3_11_cone_in_unit_ball (x z : X) :
  d+t <= 1 -> N (z-x) <= d -> cone x z `<=` B x.
Proof.
move=> radius displacement y [near _].
have distance : mdist x z <= d by rewrite metric_sym inner_metric_distanceE.
have triangle := metric_triangle x z y.
exact: (le_lt_trans triangle (lt_le_trans (ler_ltD distance near) radius)).
Qed.

Variable F : {fset X}.
Local Notation J := [the finType of (F : Type)].
Local Notation m := (#|J|).
Local Notation index := (@enum_val J predT).
Local Notation root := (@menne_unit_ball_root R X F).
Local Notation C := (@menne_component_ball_union R X F).
Variables (a f : F -> X) (shift : F -> E) (V : set GB -> \bar R).
Local Notation g i := (fun x : X => (x+shift i : X)).
Local Notation b := (fun j : F => g (root j) (a j)).
Local Notation h := (fun j : F => g (root j) (f j)).
Local Notation O i := (C a (index i) 1).
Local Notation W := (@menne_translated_sum R n k m (fun i => O i) (fun i => shift (index i)) V).
Local Notation K a f i := (\bigcup_(j in [set j : F | root j == i]) cone (a j) (f j)).
Local Notation U a f := (\bigcup_(j : F) cone (a j) (f j)).

Theorem menne_3_11_relocated_cone_union_weight :
  is_varifold V -> d+t <= 1 -> (forall j, N (f j-a j) <= d) ->
  (forall i j : F, root i <> root j -> 2 <= mdist (a i) (a j)) ->
  (forall i j : F, root i <> root j -> 2 <= mdist (b i) (b j)) ->
  varifold_weight W (U b h) = varifold_weight V (U a f).
Proof.
move=> is_V radius displacement separate_a separate_b.
have subtraction i (x y : X) : (g i y-g i x : E) = y-x.
  by rewrite opprD addrACA addrN addr0.
have translation i x z : g i @^-1` cone (g i x) (g i z) = cone x z.
  apply/seteqP; split=> y;
    by rewrite /preimage /menne_cone_part /metric_open_ball /mkset /= !inner_metric_distanceE !subtraction.
have inclusion_a i : K a f i `<=` C a i 1.
  move=> y [j same near]; exists j=> //.
  exact: (menne_3_11_cone_in_unit_ball radius (displacement j) near).
have inclusion_b i : K b h i `<=` C b i 1.
  move=> y [j same near]; exists j=> //.
  apply: (menne_3_11_cone_in_unit_ball radius _ near).
  by rewrite subtraction; exact: displacement.
have local_preimage i : (g i @^-1` U b h) `&` C a i 1 = K a f i.
  rewrite -(@menne_3_6_translated_component_preimage_balls R n F a shift i 1).
  apply/seteqP; split=> y.
  - move=> [[j _ near] in_i].
    have here : K b h (root j) (g i y) by exists j; [rewrite /mkset eqxx | exact: near].
    have same : i = root j.
      apply: contrapT=> different.
      have disjoint := @menne_component_ball_union_disjoint R X F b 1 (lexx 1) separate_b i (root j) different.
      have overlap : (C b i 1 `&` C b (root j) 1) (g i y) := conj in_i (inclusion_b _ _ here).
      by move: overlap; rewrite disjoint.
    exists j; first by rewrite /mkset same eqxx.
    change ((g i @^-1` cone (b j) (h j)) y) in near.
    by rewrite same translation in near.
  - move=> here; split.
    + have [j /eqP same near] := here.
      exists j=> //.
      change ((g i @^-1` cone (b j) (h j)) y).
      by rewrite -same translation.
    + by rewrite (@menne_3_6_translated_component_preimage_balls R n F a shift i 1); exact: inclusion_a.
pose mu := varifold_weight V.
have [measure_mu radon_mu] := allard_3_1 is_V.
rewrite menne_3_6_translated_sum_weight.
under eq_bigr do rewrite local_preimage.
pose I : {fset 'I_m} := seq_fset tt (enum 'I_m).
have enumeration : perm_eq I (enum 'I_m).
  apply: uniq_perm; [exact: fset_uniq | exact: enum_uniq |].
  by move=> i; exact: seq_fsetE.
have cover : (\bigcup_(i in [set` I]) K a f (index i)) = U a f.
  apply/seteqP; split=> y.
  - by move=> [i _ [j _ near]]; exists j.
  - move=> [j _ near]; exists (enum_rank (root j)).
    + by change (is_true (enum_rank (root j) \in I)); rewrite /I seq_fsetE mem_enum inE.
    + rewrite enum_rankK; exists j.
      * by change (is_true (root j == root j)); rewrite eqxx.
      * exact: near.
have measured i : i \in I -> measure_measurable mu (K a f (index i)).
  move=> _; apply: (radon_open_measurable radon_mu); apply: bigcup_open=> j _.
  exact: menne_3_11_cone_open.
have disjoint i j : i \in I -> j \in I -> i != j ->
  forall y, K a f (index i) y -> K a f (index j) y -> False.
  move=> _ _ /eqP different y near_i near_j.
  have different_index : index i <> index j by move/enum_val_inj.
  have separate := @menne_component_ball_union_disjoint R X F a 1 (lexx 1) separate_a
    (index i) (index j) different_index.
  have overlap : (C a (index i) 1 `&` C a (index j) 1) y :=
    conj (inclusion_a _ _ near_i) (inclusion_a _ _ near_j).
  by move: overlap; rewrite separate.
have sum := @measure_finite_disjoint_additivity R X _ mu measure_mu (fun i => K a f (index i)) I measured disjoint.
by rewrite cover (perm_big _ enumeration) big_enum in sum.
Qed.

End MultilayerRelocatedConeMass.
