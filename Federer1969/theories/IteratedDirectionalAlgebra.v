(** Federer (1969), 3.1.11, pp. 220-223, supporting 5.2.10, p. 545, and
    5.2.11, pp. 548-549: algebraic laws of the iterated directional
    derivatives D_(v_1, ..., v_k) f = D_(v_1) D_(v_2, ..., v_k) f.
    - Bounded linear images and sums: D_s (T o f) = T (D_s f) and
      D_s (f + g) = D_s f + D_s g, hence D_s of finite sums.
    - Concatenation: if D_t f = F on the whole space, then
      D_(s ++ t) f = D_s F (both directions).
    - Symmetry: for f of class k, D_s f(a) = D_t f(a) whenever s and t
      have size k and are permutations of each other (3.1.11, p. 220).
    - The iterated Laplacian: if Lap^j f = g on R^m, then g(x) is the sum
      of the iterated partial derivatives D_(i_1, i_1, ..., i_j, i_j) f(x),
      whenever these exist (5.2.10, p. 545). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness FiniteCoordinates RealNormUP
  NormedCurveDerivativeUP NormRegularity NormClassHigherUP
  ContinuousMultilinearSealed NormHigherSymmetricFormUP
  NormHigherFormIteratedDirections SymmetricAlgebra
  NormIteratedDirectionalUP NormIteratedDirectionalLaws LaplacianOperator
  CoordinatePartials.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LinearAlgebraOfDirectionals.
Variable R : realType.
Variable X : lmodType R.
Variables Y Z : lmodType R.
Variables (NY : Y -> R) (NZ : Z -> R).
Hypotheses (hNY : is_real_norm NY) (hNZ : is_real_norm NZ).

Let linear_sub (T : Y -> Z) : linear T -> forall p q, T (p - q) = T p - T q.
Proof.
move=> hT p q; have := hT (-1) q p.
by rewrite !scaleN1r (addrC (- q)) (addrC (- T q)).
Qed.

Let linear_scale (T : Y -> Z) : linear T -> forall c p, T (c *: p) = c *: T p.
Proof.
move=> hT c p.
have h0 : T 0 = 0.
  by have := linear_sub hT 0 0; rewrite subrr=> ->; rewrite subrr.
by have := hT c p 0; rewrite !addr0 h0 addr0.
Qed.

(** Source for [punctured_norm_limit_linear]: Federer 2.9.22, p. 167:
    a bounded linear map preserves limits. *)
Lemma punctured_norm_limit_linear (T : Y -> Z) (C : R) (u : R -> Y) (y : Y) :
  linear T -> 0 <= C -> (forall z, NZ (T z) <= C * NY z) ->
  punctured_norm_limit NY u y ->
  punctured_norm_limit NZ (fun t => T (u t)) (T y).
Proof.
move=> hT hC hB hu eps heps.
have hC1 : 0 < C + 1 by lra.
have [d [hd hb]] := hu (eps / (C + 1)) (divr_gt0 heps hC1).
exists d; split=> // t ht.
rewrite -(linear_sub hT); apply: le_lt_trans (hB _) _.
have hn := real_seminorm_nonnegative hNY.1 (u t - y).
have h1 := hb t ht.
have h2 : NY (u t - y) * (C + 1) < eps by rewrite -ltr_pdivlMr.
apply: le_lt_trans h2.
by rewrite [C * _]mulrC; apply: ler_wpM2l=> //; lra.
Qed.

(** Source for [iterated_directional_linear_image]: Federer 3.1.11,
    p. 223: D_s (T o f)(a) = T (D_s f(a)) for a bounded linear map T. *)
Lemma iterated_directional_linear_image (A : X -> Prop) (f : X -> Y)
    (T : Y -> Z) (C : R) :
  linear T -> 0 <= C -> (forall z, NZ (T z) <= C * NY z) ->
  forall s a y, has_norm_iterated_directional NY A f s a y ->
  has_norm_iterated_directional NZ A (fun x => T (f x)) s a (T y).
Proof.
move=> hT hC hB; elim=> [|v s IH] a y /=.
  by move=> [ha ->]; split.
move=> [g [hg [[r [hr hLine]] hLim]]].
have [G hG] := norm_iterated_directional_representative_exists hNZ A
  (fun x => T (f x)) s.
exists G; split; first by move=> x z hz; exact: hG.
have hAgree t : `|t| < r -> G (a + t *: v) = T (g (a + t *: v)).
  move=> ht; have [z hz] := hLine t ht.
  by rewrite (hg _ _ hz); exact: hG _ _ (IH _ _ hz).
split.
  exists r; split=> // t ht; have [z hz] := hLine t ht.
  by exists (T z); exact: IH.
have hLimT := punctured_norm_limit_linear hT hC hB hLim.
move=> eps heps; have [d [hd hb]] := hLimT eps heps.
exists (Num.min d r); split; first by rewrite lt_min hd hr.
move=> t /andP [ht0 htd].
have htd' : `|t| < d by move: htd; rewrite lt_min=> /andP [].
have htr : `|t| < r by move: htd; rewrite lt_min=> /andP [].
have h0 : `|(0 : R)| < r by rewrite normr0.
have hA0 := hAgree 0 h0; rewrite scale0r addr0 in hA0.
have hQ : t^-1 *: (G (a + t *: v) - G a) =
    T (t^-1 *: (g (a + t *: v) - g a)).
  by rewrite hAgree // hA0 (linear_scale hT) (linear_sub hT).
by rewrite hQ; exact: hb t (introT andP (conj ht0 htd')).
Qed.

(** Source for [iterated_directional_add]: Federer 3.1.11, p. 223:
    D_s (f + h)(a) = D_s f(a) + D_s h(a). *)
Lemma iterated_directional_add (A : X -> Prop) (f h : X -> Y) :
  forall s a y z, has_norm_iterated_directional NY A f s a y ->
  has_norm_iterated_directional NY A h s a z ->
  has_norm_iterated_directional NY A (fun x => f x + h x) s a (y + z).
Proof.
elim=> [|v s IH] a y z /=.
  by move=> [ha ->] [_ ->]; split.
move=> [g [hg [[r [hr hLine]] hLim]]] [k [hk [[r' [hr' hLine']] hLim']]].
have [G hG] := norm_iterated_directional_representative_exists hNY A
  (fun x => f x + h x) s.
pose rr := Num.min r r'.
have hrr : 0 < rr by rewrite lt_min hr hr'.
have hrr1 (t : R) : `|t| < rr -> `|t| < r by rewrite lt_min=> /andP [].
have hrr2 (t : R) : `|t| < rr -> `|t| < r' by rewrite lt_min=> /andP [].
exists G; split; first by move=> x w hw; exact: hG.
have hAgree t : `|t| < rr ->
    G (a + t *: v) = g (a + t *: v) + k (a + t *: v).
  move=> ht; have [w hw] := hLine t (hrr1 t ht).
  have [w' hw'] := hLine' t (hrr2 t ht).
  by rewrite (hg _ _ hw) (hk _ _ hw'); exact: hG _ _ (IH _ _ _ hw hw').
split.
  exists rr; split=> // t ht.
  have [w hw] := hLine t (hrr1 t ht); have [w' hw'] := hLine' t (hrr2 t ht).
  by exists (w + w'); exact: IH.
have hSum := punctured_norm_limit_add hNY hLim hLim'.
move=> eps heps; have [d [hd hb]] := hSum eps heps.
exists (Num.min d rr); split; first by rewrite lt_min hd hrr.
move=> t /andP [ht0 htd].
have htd' : `|t| < d by move: htd; rewrite lt_min=> /andP [].
have htr : `|t| < rr by move: htd; rewrite lt_min=> /andP [].
have h0 : `|(0 : R)| < rr by rewrite normr0.
have hA0 := hAgree 0 h0; rewrite scale0r addr0 in hA0.
rewrite hAgree // hA0 opprD addrACA scalerDr.
exact: hb t (introT andP (conj ht0 htd')).
Qed.

(** Source for [iterated_directional_zero]: Federer 3.1.11, p. 223:
    every iterated directional derivative of the zero map on X is zero. *)
Lemma iterated_directional_zero (s : seq X) (a : X) :
  has_norm_iterated_directional NY setT (fun _ => 0 : Y) s a 0.
Proof.
elim: s a=> [|v s IH] a /=; first by split.
exists (fun _ => 0); split.
  by move=> x z hz; exact: (norm_iterated_directional_unique hNY (IH x) hz).
split.
  by exists 1; split=> // t _; exists 0; exact: IH.
move=> eps heps; exists 1; split=> // t _.
by rewrite subrr scaler0 subrr (real_seminorm_zero hNY.1).
Qed.

(** Source for [iterated_directional_sum]: Federer 3.1.11, p. 223:
    D_s (sum_l F_l)(a) = sum_l D_s F_l(a). *)
Lemma iterated_directional_sum (I : eqType) (r : seq I) (F : I -> X -> Y)
    (y : I -> Y) (s : seq X) (a : X) :
  (forall l, l \in r ->
    has_norm_iterated_directional NY setT (F l) s a (y l)) ->
  has_norm_iterated_directional NY setT (fun x => \sum_(l <- r) F l x) s a
    (\sum_(l <- r) y l).
Proof.
elim: r=> [|l r IH] hF.
  rewrite big_nil.
  have -> : (fun x => \sum_(l <- [::]) F l x) = (fun _ => 0 : Y).
    by apply: funext=> x; rewrite big_nil.
  exact: iterated_directional_zero.
rewrite big_cons.
have -> : (fun x => \sum_(i <- l :: r) F i x) =
    (fun x => F l x + \sum_(i <- r) F i x).
  by apply: funext=> x; rewrite big_cons.
apply: iterated_directional_add; first exact: hF (mem_head _ _).
by apply: IH=> i hi; apply: hF; rewrite in_cons hi orbT.
Qed.

(** Source for [iterated_directional_cat]: Federer 3.1.11, p. 223, the
    recursion D_(s ++ t) f = D_s (D_t f): if D_t f = F on X and
    D_s F(a) = y, then D_(s ++ t) f(a) = y. *)
Lemma iterated_directional_cat (f F : X -> Y) (t : seq X) :
  (forall x, has_norm_iterated_directional NY setT f t x (F x)) ->
  forall s a y, has_norm_iterated_directional NY setT F s a y ->
  has_norm_iterated_directional NY setT f (s ++ t) a y.
Proof.
move=> hF; elim=> [|v s IH] a y /=.
  by move=> [_ ->]; exact: hF.
move=> [g [hg hLD]]; have [[r [hr hLine]] _] := hLD.
have [G hG] := norm_iterated_directional_representative_exists hNY setT f
  (s ++ t).
pose g' x := if pselect (exists z, has_norm_iterated_directional NY setT F
  s x z) then g x else G x.
exists g'; split.
  move=> x z hz; rewrite /g'; case: pselect=> [hex|hnex]; last exact: hG.
  have [z1 hz1] := hex; rewrite (hg _ _ hz1).
  exact: (norm_iterated_directional_unique hNY (IH _ _ hz1) hz).
have hAgree (u : R) : `|u| < r -> g (a + u *: v) = g' (a + u *: v).
  move=> ht; rewrite /g'; case: pselect=> // hn.
  by exfalso; apply: hn; exact: hLine u ht.
apply: (norm_line_derivative_local_agreement hr hAgree _ hLD).
exists r; split=> // u ht; have [z hz] := hLine u ht.
by exists z; exact: IH.
Qed.

(** Source for [iterated_directional_uncat]: Federer 3.1.11, p. 223, the
    converse: if D_t f = F on X and D_(s ++ t) f(a) = y, then
    D_s F(a) = y. *)
Lemma iterated_directional_uncat (f F : X -> Y) (t : seq X) :
  (forall x, has_norm_iterated_directional NY setT f t x (F x)) ->
  forall s a y, has_norm_iterated_directional NY setT f (s ++ t) a y ->
  has_norm_iterated_directional NY setT F s a y.
Proof.
move=> hF; elim=> [|v s IH] a y /=.
  move=> hy; split=> //.
  exact: (norm_iterated_directional_unique hNY hy (hF a)).
move=> [g [hg hLD]]; have [[r [hr hLine]] _] := hLD.
have [G hG] := norm_iterated_directional_representative_exists hNY setT F s.
exists G; split; first by move=> x z hz; exact: hG.
have hAgree (u : R) : `|u| < r -> g (a + u *: v) = G (a + u *: v).
  move=> ht; have [z hz] := hLine u ht.
  by rewrite (hg _ _ hz); apply: esym; exact: hG _ _ (IH _ _ hz).
apply: (norm_line_derivative_local_agreement hr hAgree _ hLD).
exists r; split=> // u ht; have [z hz] := hLine u ht.
by exists z; exact: IH.
Qed.
End LinearAlgebraOfDirectionals.

Section SymmetryOfDirectionals.
Variable R : realType.
Variables X Y : lmodType R.
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Local Notation Z := (fun j =>
  @ContinuousMultilinear.space R j X Y NX NY hNX hNY).
Local Notation ev := (fun j =>
  @ContinuousMultilinear.evaluation R j X Y NX NY hNX hNY).
Local Notation ZN := (fun j =>
  @ContinuousMultilinear.norm R j X Y NX NY hNX hNY).
Local Notation hZ := (fun j =>
  @ContinuousMultilinear.laws R j X Y NX NY hNX hNY).

(** Source for [iterated_directional_symmetric]: Federer 3.1.11,
    pp. 220 and 223: if f is of class k on the open set A, the iterated
    directional derivative of order k at a is a symmetric function of the
    directions. *)
Lemma iterated_directional_symmetric (A : X -> Prop) (f : X -> Y) (k : nat)
    (s t : seq X) (a : X) (y z : Y) :
  norm_class hNX hNY A f k -> size s = k -> perm_eq s t ->
  has_norm_iterated_directional NY A f s a y ->
  has_norm_iterated_directional NY A f t a z -> y = z.
Proof.
move=> hC hs hst hy hz.
have ha := norm_iterated_directional_domain hy.
have [_ [H [hH _]]] := hC.
have [Phi hForm] := @norm_higher_differential_form_exists R X Y NX NY hNX hNY
  Z ev ZN hZ A f k a (H a) (hH a ha).
have ht : size t = k by rewrite -(perm_size hst).
have hS := @norm_higher_form_iterated_directions R X Y NX NY hNX hNY
  Z ev ZN hZ A f k s a Phi hs hForm.
have hT := @norm_higher_form_iterated_directions R X Y NX NY hNX hNY
  Z ev ZN hZ A f k t a Phi ht hForm.
have hRev : perm_eq (rev s) (rev t) by rewrite perm_rev perm_sym perm_rev
  perm_sym.
rewrite (symmetric_word_permutation hRev) in hS.
rewrite (norm_iterated_directional_unique hNY hy hS).
exact: (norm_iterated_directional_unique hNY hT hz).
Qed.
End SymmetryOfDirectionals.

Section LaplacianWords.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation e := (@coordinate_basis R m).
Variable Y : lmodType R.
Variable NY : Y -> R.
Hypothesis hNY : is_real_norm NY.

(** Source for [iterated_laplacian_words_value]: Federer 5.2.10,
    p. 545: if Lap^j f = g on R^m and the iterated partial derivatives
    D_(i_1, i_1, ..., i_j, i_j) f(x) exist, then g(x) is their sum. *)
Lemma iterated_laplacian_words_value (j : nat) (f g : X -> Y) (x : X)
    (V : seq 'I_m -> Y) :
  is_iterated_laplacian hNY j setT f g ->
  (forall w, w \in laplacian_words m j ->
    has_norm_iterated_directional NY setT f [seq e i | i <- w] x (V w)) ->
  g x = \sum_(w <- laplacian_words m j) V w.
Proof.
elim: j f V=> [|j IH] f V /=.
  move=> hg hV; rewrite big_seq1 (hg x Logic.I).
  have [_ ->] := hV [::] (mem_head _ _); by [].
move=> [h [[_ hLap] hIt]] hV.
have hP (i : 'I_m) : exists P : X -> Y, forall y,
    has_norm_iterated_directional NY setT f [:: e i; e i] y (P y).
  have [P hP] := norm_iterated_directional_representative_exists hNY setT f
    [:: e i; e i].
  exists P=> y; have [p [hp _]] := hLap y Logic.I.
  by rewrite (hP _ _ (hp i)); exact: hp i.
have [P hPi] := choice hP.
have hh : h = (fun y => \sum_(i <- index_enum 'I_m) P i y).
  apply: funext=> y; have [p [hp ->]] := hLap y Logic.I.
  apply: eq_bigr=> i _.
  exact: (norm_iterated_directional_unique hNY (hp i) (hPi i y)).
rewrite (IH h (fun w => \sum_(i <- index_enum 'I_m) V (w ++ [:: i; i])))
  //; last first.
  move=> w hw; rewrite hh; apply: (iterated_directional_sum hNY)=> i _.
  apply: (iterated_directional_uncat hNY (hPi i)).
  have hmem : w ++ [:: i; i] \in laplacian_words m j.+1.
    by apply/allpairsP; exists (w, i); rewrite /= mem_enum.
  by have := hV _ hmem; rewrite map_cat.
rewrite big_allpairs_dep /=; apply: eq_bigr=> w _.
by rewrite big_enum.
Qed.
End LaplacianWords.
