(** OpenAI (2026), Lemma 7.1. Recovery of a coefficient by sampling *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitCircleWeight FitGrid.
From Federer Require Import GrassmannAbbreviations RealTrigonometryUP
  CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitPhase FitSumExistence FitSum FitSynthesis
  FitTensor FitProductLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples.

Section FitRecovery.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation G := (@aer_fit_grid m).
Local Notation W := (@aer_fit_wiener R m).
Local Notation W1 := (@aer_fit_circle_weight R).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_phase R).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation abs := (@aer_fit_absolute R _ CR N).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mode := (fun (k : int) (x : R) => P (k%:~R*x)).
Local Notation circle a := (@aer_fit_synthesis R _ R a mode).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation phase := (@aer_fit_character R m).
Local Notation sample := (@aer_fit_sample R).
Local Notation F0 n := {ffun 'I_m -> 'I_n}.

(** Source for [aer_fit_node]: blueprint eq:ce:inverse.
    The midpoints lie in the open fundamental cube. *)
Definition aer_fit_node n (j : F0 n) : E := [ffun i => sample (j i)].
Local Notation node := aer_fit_node.

(** Source for [aer_fit_node_inside]: blueprint eq:ce:inverse.
    Check each coordinate of the sample point. *)
Lemma aer_fit_node_inside n (j : F0 n) : aer_fit_cube (node j).
Proof.
by move=> i; rewrite /node ffunE; exact: aer_fit_sample_inside.
Qed.

(** Source for [aer_fit_sample_lattice]: blueprint eq:ce:inverse.
    Summing a lattice character on the grid gives a product
    of one-dimensional geometric sums. *)
Lemma aer_fit_sample_lattice n (k : L) :
  (0 < n)%N -> (forall i, 2* `|nu k i| <= n%:R) ->
  (\sum_(j : F0 n) phase k (node j)) =
    if k == 0 then (n%:R:C)^+m else 0.
Proof.
move=> np range.
have same : (\sum_(j : F0 n) phase k (node j)) =
    \prod_(i<m) \sum_(a<n) P (nu k i*sample a).
  rewrite bigA_distr_bigA; apply: eq_bigr=> j _.
  rewrite aer_fit_character_factor.
  by apply: eq_bigr=> i _; rewrite /node ffunE.
rewrite same; case: (eqVneq k 0)=> [eqn|ne].
- have ext : (\prod_(i<m) \sum_(a<n) P (nu k i*sample a)) =
      \prod_(i<m) (n%:R:C).
    apply: eq_bigr=> i _; rewrite (@aer_fit_sample_mode R n (k i) np (range i)).
    by rewrite eqn ffunE eqxx.
  by rewrite ext prodr_const card_ord.
have [i hit] : exists i, k i != 0.
  apply: contrapT=> out.
  apply: (negP ne); apply/eqP; apply/ffunP=> i.
  rewrite ffunE; case: (eqVneq (k i) 0)=> // hit.
  by exfalso; apply: out; exists i.
by rewrite (bigD1 i) //= (@aer_fit_sample_mode R n (k i) np (range i)) (negbTE hit) mul0r.
Qed.

(** Source for [aer_fit_sample_size]: blueprint eq:ce:inverse.
    A sufficiently large grid separates a prescribed frequency
    from all the other terms of the polynomial. *)
Lemma aer_fit_sample_size (D : {fset L}) (h : L) :
  exists n, (0 < n)%N /\ forall k, k \in D ->
    forall i, 2* `|nu (k-h) i| <= n%:R.
Proof.
pose price (k : L) i := 2* `|nu (k-h) i|.
pose c k := \sum_(i<m) price k i.
pose s := \sum_(k <- D) c k.
have pn k i : 0 <= price k i by rewrite /price mulr_ge0 ?normr_ge0 ?ler0n.
have cp k : 0 <= c k by apply: sumr_ge0=> i _; exact: pn.
have sn : 0 <= s by apply: sumr_ge0=> k _; exact: cp.
pose n := Num.Def.archi_bound s.
have hi : s < n%:R := archi_boundP sn.
exists n; split.
- by have := le_lt_trans sn hi; rewrite ltr0n.
move=> k hit i.
apply: le_trans _ (ltW hi); rewrite /s (big_fsetD1 _ hit).
have nn : 0 <= \sum_(l <- D `\ k) c l by apply: sumr_ge0=> l _; exact: cp.
have part : c k <= c k+\sum_(l <- D `\ k) c l by rewrite lerDl.
apply: le_trans _ part.
rewrite /c (bigD1 i) //= lerDl.
by apply: sumr_ge0=> l _; exact: pn.
Qed.

(** Source for [aer_fit_sample_coefficient]: blueprint eq:ce:inverse.
    Every coefficient is bounded by the supremum of the polynomial
    on the fundamental cube. *)
Theorem aer_fit_sample_coefficient (D : {fset L}) (h : L) (a : L -> C) M :
  h \in D ->
  (forall x, aer_fit_cube x -> N (\sum_(k <- D) a k*phase k x) <= M) ->
  N (a h) <= M.
Proof.
move=> hd bound.
have [n [np cap]] := aer_fit_sample_size D h.
pose g (j : F0 n) := (\sum_(k <- D) a k*phase k (node j))*phase (-h) (node j).
have value : (\sum_(j : F0 n) g j) = a h*(n%:R:C)^+m.
  have same : (\sum_(j : F0 n) g j) =
      \sum_(k <- D) a k*\sum_(j : F0 n) phase (k-h) (node j).
    transitivity (\sum_(k <- D) \sum_(j : F0 n) a k*phase (k-h) (node j)).
    - rewrite [in RHS]exchange_big; apply: eq_bigr=> j _.
      rewrite /g mulr_suml; apply: eq_bigr=> k _.
      by rewrite -mulrA -aer_fit_character_frequency.
    by apply: eq_bigr=> k _; rewrite mulr_sumr.
  rewrite same (big_fsetD1 _ hd) (aer_fit_sample_lattice np (cap h hd)) subrr eqxx.
  rewrite /= big1_fset ?addr0 //.
  move=> k hit _.
  move: hit; rewrite in_fsetD1=> /andP[ne kd].
  by rewrite (aer_fit_sample_lattice np (cap k kd)) subr_eq0 (negbTE ne) mulr0.
have le : N (\sum_(j : F0 n) g j) <= \sum_(j : F0 n) M.
  apply: le_trans (real_seminorm_sum gn.1 g) _; apply: ler_sum=> j _.
  rewrite /g complex_modulus_mul aer_fit_character_modulus mulr1.
  exact (bound _ (aer_fit_node_inside j)).
have pos : 0 < (n%:R:R)^+m by rewrite exprn_gt0 ?ltr0n.
have same : (n%:R:C)^+m = emb ((n%:R:R)^+m) by rewrite rmorphXn rmorph_nat.
by rewrite value same complex_modulus_mul complex_modulus_real (ger0_norm (ltW pos))
  sumr_const card_ffun !card_ord -[M *+ _]mulr_natr natrX (ler_pM2r pos) in le.
Qed.
(** Source for [aer_fit_recovery]: blueprint eq:ce:inverse.
    If the series vanishes on the open fundamental cube,
    its coefficients vanish. Approximate uniformly by a polynomial
    whose frequencies include the prescribed index. *)
Theorem aer_fit_recovery t a M :
  0 <= t -> @aer_fit_wiener R m t a M ->
  (forall x, aer_fit_cube x -> aer_fit_function a x = 0) ->
  forall k, a k = 0.
Proof.
move=> tp bd zero k.
case: (eqVneq (a k) 0)=> [//|ne].
have pos := complex_modulus_gt0 ne.
have half : 0 < N (a k)/2 by lra.
have finite := aer_fit_wiener_absolute tp bd.
have [A hit] := @aer_fit_synthesis_limit R _ E a phase M
  (@aer_fit_character_modulus R m) finite _ half.
pose B := k |` A.
have small x (inX : aer_fit_cube x) :
    N (\sum_(i <- B) a i*phase i x) <= N (a k)/2.
  have le := hit B (fsubsetU1 k A) x.
  have eqn : aer_fit_synthesis a phase x = 0 := zero _ inX.
  by rewrite eqn sub0r (real_seminorm_negate gn.1) in le; exact (ltW le).
have le := aer_fit_sample_coefficient (fset1U1 k A) small.
have lt : N (a k)/2 < N (a k) by rewrite ltr_pdivrMr // mulr_natr mulr2n ltrDl.
by rewrite (lt_geF lt) in le.
Qed.
End FitRecovery.
