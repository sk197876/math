(** Allard (1972), use of 3.4(1) in 5.5(1), p. 451.
    Every sequence of blowups with dilation tending to
    infinity has a subsequence converging to a tangent.
    Use the same bounded weak metric as in 3.4(1). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology sequences normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness MetricDensities
  EuclideanMetricSeparability.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures
  AllardWeakTopology AllardWeakConvergence AllardWeakMetric AllardCountableDense
  AllardVarifoldBlowup AllardVarifoldTangents AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Import numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BlowupSubsequence.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation WS := (allard_weak_space R GB).
Variable V : set GB -> \bar R.
Variable a : X.
Variable c : nat -> R.

Theorem allard_blowup_tangent_subsequence :
  is_varifold V -> (upper_metric_density k (varifold_weight V) a < +oo)%E ->
  (forall j, 1 <= c j) -> c @ \oo --> +oo ->
  exists (p : nat -> nat) (W : WS),
    [ /\ (forall i, (p i < p i.+1)%N), varifold_tangents V a W &
      (fun i => (varifold_blowup V a (c (p i)) : WS)) @ \oo --> W ].
Proof.
move=> is_V upper c1 infinite.
have [D [countable_D dense_D]] := @grassmann_bundle_separable R n k.
have locally_compact := @grassmann_bundle_locally_compact R n k.
pose G := [set U : set GB | exists j, U = @tangent_cylinder R n k j].
pose bound := @tangent_bound R n k V a.
pose M := [set mu : WS | is_allard_radon_measure mu /\
  forall U, G U -> (mu U <= (bound U)%:E)%E].
have open_G U : G U -> open U by move=> [j ->]; exact: tangent_cylinder_open.
have cover_G : [set: GB] `<=` \bigcup_(U in G) U := @tangent_cylinder_cover R n k.
have bound0 U : G U -> 0 <= bound U.
  by move=> [j ->]; exact: (@tangent_boundP R n k V a is_V upper j).1.
have [l [Dd [test [test_K dense_test test_01 approx test_enum]]]] :=
  new_countable_dense_enumeration countable_D dense_D locally_compact.
have [nonnegative triangle neighbourhood sequential] :=
  @new_weak_metric R GB D countable_D dense_D locally_compact l Dd test
    test_K dense_test test_01 approx test_enum G bound M
    open_G cover_G bound0 (erefl M).
pose V_ j := (varifold_blowup V a (c j) : WS).
have in_M j : M (V_ j) := @tangent_blowup_bounded R n k V a is_V upper (c j) (c1 j).
have [p [W [increasing W_M weak]]] := sequential V_ in_M.
have is_W : is_varifold W.
  have [measure_W radon_W] :=
    @allard_2_6_2_allard_to_federer R GB D W countable_D dense_D locally_compact W_M.1.
  by split.
have subseq_inf : (fun i => c (p i)) @ \oo --> +oo.
  have beyond i : (i <= p i)%N.
    by elim: i=> [//|i previous]; exact: leq_ltn_trans previous (increasing i).
  apply/cvgryPge=> b.
  have /cvgryPge /(_ b) [N _ selected] := infinite.
  by exists N=> // i Ni; exact: selected _ (leq_trans Ni (beyond i)).
exists p, W; split=> //.
apply/(@varifold_tangents_blowup R n k V a W is_V).
split; first exact: is_W.
exists (fun i => c (p i)); split=> // i.
exact: lt_le_trans ltr01 (c1 _).
Qed.

End BlowupSubsequence.

Section BlowupCompactMass.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation WS := (allard_weak_space R GB).
Variable V : set GB -> \bar R.
Variable a : X.

Lemma allard_blowup_compact_mass_vanish (K : set X) :
  is_varifold V -> (upper_metric_density k (varifold_weight V) a < +oo)%E ->
  compact K -> (forall W, varifold_tangents V a W -> varifold_weight W K = 0%E) ->
  forall e : R, 0 < e -> exists b : R, 1 <= b /\ forall r : R, b <= r ->
    (varifold_weight (varifold_blowup V a r) K <= e%:E)%E.
Proof.
move=> is_V upper compact_K all_zero e e0.
apply: contrapT=> none.
have select i : exists r : R, i.+1%:R <= r /\
    (e%:E < varifold_weight (varifold_blowup V a r) K)%E.
  apply: contrapT=> no_r; apply: none.
  exists (i.+1%:R); split; first by rewrite ler1n.
  move=> r ir; rewrite leNgt; apply/negP=> mass_e; apply: no_r.
  by exists r.
have [c property] := choice select.
have c1 i : 1 <= c i by apply: le_trans (property i).1; rewrite ler1n.
have infinite : c @ \oo --> +oo.
  apply/cvgryPge=> b.
  have real_bound := archi_boundP (normr_ge0 b).
  exists (Num.Def.archi_bound `|b|)=> // i hi.
  apply: le_trans _ (property i).1.
  apply: ltW (lt_le_trans (le_lt_trans (ler_norm b) real_bound) _).
  by rewrite ler_nat; exact: leq_trans hi (leqnSn i).
have [p [W [_ tangent weak]]] := @allard_blowup_tangent_subsequence R n k V a c
  is_V upper c1 infinite.
have [is_W _] := (@varifold_tangents_blowup R n k V a W is_V).1 tangent.
pose V_ i := varifold_blowup V a (c (p i)).
have is_V_ i := @varifold_blowup_varifold R n k V a (c (p i)) is_V
  (lt_le_trans ltr01 (c1 _)).
have weight_weak := varifold_weight_weak_cvg is_V_ is_W weak.
have [D [countable_D dense_D]] := euclidean_metric_separable R n.
have [_ compact_bound] := (allard_2_6_2_c countable_D dense_D
  (@euclidean_metric_locally_compact R n)
  (fun i => varifold_weight_allard_radon (is_V_ i))
  (varifold_weight_allard_radon is_W)).1 weight_weak.
have zero := compact_bound K compact_K.
rewrite (all_zero W tangent) in zero.
have [N _ hN] := limn_esup_lt (u := fun i => varifold_weight (V_ i) K) (c := e%:E)
  (le_lt_trans zero (ltac:(by rewrite lte_fin) : (0 < e%:E)%E)).
have lt_back := hN N (leqnn N).
by move: (lt_trans lt_back (property (p N)).2); rewrite ltxx.
Qed.

End BlowupCompactMass.
