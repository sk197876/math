(** Federer (1969), 5.2.10, p. 545: the Laplacian differential operator
      Lap f = sum_(i=1)^m D_ii f
    for every function f of class 2 on an open subset of R^m, and its
    iterates Lap^k. The second partial derivative D_ii f is the iterated
    directional derivative D_(e_i, e_i) f of 3.1.11, p. 223, taken on the
    actual domain of f. The relation [is_laplacian A f g] states that f is
    of class 2 on A and that g(x) = Lap f(x) for x in A; the values of g
    outside A are not specified. [is_iterated_laplacian k A f g] states
    that g(x) = Lap^k f(x) for x in A, with Lap^(k+1) f = Lap^k (Lap f).
    The file proves that these values are unique and that the operators
    commute with multiplication by scalars. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness FiniteCoordinates RealNormUP
  NormDifferentialUP
  NormPartialDerivative NormedCurveDerivativeUP NormRegularity
  NormRegularityOperations NormIteratedDirectionalUP
  NormIteratedDirectionalLaws EuclideanCoordinateMetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [punctured_norm_limit_scale]: Federer 2.9.22, p. 167,
    supporting 5.2.10, p. 545. A scalar multiple of a curve has the
    scalar multiple of its limit. *)
Lemma punctured_norm_limit_scale (R : realType) (Y : lmodType R)
    (NY : Y -> R) (hNY : is_real_norm NY) (u : R -> Y) (y : Y) (c : R) :
  punctured_norm_limit NY u y ->
  punctured_norm_limit NY (fun t => c *: u t) (c *: y).
Proof.
move=> hu e he.
have hc : 0 < `|c| + 1 by rewrite ltr_pwDr ?ltr01.
have [d [hd hb]] := hu (e / (`|c| + 1)) (divr_gt0 he hc).
exists d; split=> // t ht.
rewrite -scalerBr (real_seminorm_scale hNY.1).
have hb' := hb t ht.
have hn := real_seminorm_nonnegative hNY.1 (u t - y).
have hle : `|c| * NY (u t - y) <= (`|c| + 1) * NY (u t - y).
  by rewrite ler_wpM2r // lerDl ler01.
apply: le_lt_trans hle _.
by rewrite mulrC -ltr_pdivlMr // mulrC.
Qed.

(** Source for [regular_scaleE]: Federer 5.2.10, p. 545, for real-valued
    functions: scalar multiplication on R is the product. *)
Lemma regular_scaleE (R : realType) (a b : R) : a *: (b : R^o) = a * b.
Proof. by []. Qed.

Section Laplacian.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation e := (@coordinate_basis R m).
Variable Y : lmodType R.
Variable NY : Y -> R.
Hypothesis hNY : is_real_norm NY.

(** Source for [is_laplacian]: Federer 5.2.10, p. 545, the defining
    formula Lap f = sum_(i=1)^m D_ii f for f of class 2 on the open set A.
    Here D_ii f(x) is the iterated directional derivative of 3.1.11,
    p. 223, in the direction sequence (e_i, e_i). *)
Definition is_laplacian (A : X -> Prop) (f g : X -> Y) : Prop :=
  norm_class hN hNY A f 2 /\
  forall x, A x -> exists p : 'I_m -> Y,
    (forall i, has_norm_iterated_directional NY A f [:: e i; e i] x (p i)) /\
    g x = \sum_i p i.

(** Source for [is_iterated_laplacian]: Federer 5.2.10, pp. 545-546,
    the powers Lap^k used in the displayed formulae. The power Lap^0 is
    the identity on A and Lap^(k+1) f = Lap^k (Lap f). *)
Fixpoint is_iterated_laplacian (k : nat) (A : X -> Prop) (f g : X -> Y) :
    Prop :=
  if k is k'.+1 then
    exists h : X -> Y, is_laplacian A f h /\ is_iterated_laplacian k' A h g
  else forall x, A x -> g x = f x.

(** Source for [iterated_directional_rescale]: Federer 3.1.11, p. 223,
    supporting 5.2.10, p. 545. If f' = c f on A, then the iterated
    directional derivatives of f' are c times those of f. *)
Lemma iterated_directional_rescale (A : X -> Prop) (f f' : X -> Y) (c : R)
    (s : seq X) :
  (forall x, A x -> f' x = c *: f x) ->
  forall a y, has_norm_iterated_directional NY A f s a y ->
  has_norm_iterated_directional NY A f' s a (c *: y).
Proof.
move=> hf; elim: s=> [|v s IH] a y /=.
  by move=> [ha ->]; split=> //; rewrite hf.
move=> [g [hg [[r [hr hLine]] hLim]]].
have [G hG] := norm_iterated_directional_representative_exists hNY A f' s.
exists G; split; first by move=> x z hz; exact: hG.
have hAgree t : `|t| < r -> G (a + t *: v) = c *: g (a + t *: v).
  move=> ht; have [z hz] := hLine t ht.
  by rewrite (hg _ _ hz); exact: hG _ _ (IH _ _ hz).
split.
  exists r; split=> // t ht; have [z hz] := hLine t ht.
  by exists (c *: z); exact: IH.
have hLimc := punctured_norm_limit_scale hNY c hLim.
move=> eps heps; have [d [hd hb]] := hLimc eps heps.
exists (Num.min d r); split; first by rewrite lt_min hd hr.
move=> t /andP [ht0 htd].
have htd' : `|t| < d by move: htd; rewrite lt_min=> /andP [].
have htr : `|t| < r by move: htd; rewrite lt_min=> /andP [].
have h0 : `|(0 : R)| < r by rewrite normr0.
have hA0 := hAgree 0 h0; rewrite scale0r addr0 in hA0.
rewrite hAgree // hA0 -scalerBr scalerA mulrC -scalerA.
exact: hb t (introT andP (conj ht0 htd')).
Qed.

(** Source for [iterated_directional_partial_step]: Federer 3.1.11,
    p. 223, the recursion D_(e_i, nu) f = D_i D_nu f. On an open domain A,
    a partial derivative of the field of iterated derivatives extends
    the sequence of directions by e_i. *)
Lemma iterated_directional_partial_step (A : X -> Prop) (f F : X -> Y)
    (s : seq X) (i : 'I_m) (a : X) (y : Y) :
  (forall x, A x -> has_norm_iterated_directional NY A f s x (F x)) ->
  norm_domain_interior N A a ->
  has_norm_partial_derivative NY F a i y ->
  has_norm_iterated_directional NY A f (e i :: s) a y.
Proof.
move=> hF [r [hr hBall]] hP.
exists F; split.
  move=> x z hz.
  have hx := norm_iterated_directional_domain hz.
  exact (norm_iterated_directional_unique hNY (hF x hx) hz).
split; last exact: hP.
exists r; split=> // t ht.
have hN1 : N (t *: e i) < r.
  by rewrite (real_seminorm_scale hN.1) euclidean_coordinate_unit_norm mulr1.
by exists (F (a + t *: e i)); exact: hF _ (hBall _ hN1).
Qed.

(** Source for [laplacian_of_partials]: Federer 5.2.10, p. 545. If f is
    of class 2 on the open set A, the fields Df_i are the partial
    derivatives D_i f on A and p_i(x) = D_i Df_i(x), then
    Lap f(x) = sum_i p_i(x) for x in A. *)
Lemma laplacian_of_partials (A : X -> Prop) (f g : X -> Y)
    (Df : 'I_m -> X -> Y) (p : 'I_m -> X -> Y) :
  norm_class hN hNY A f 2 ->
  (forall i x, A x -> has_norm_partial_derivative NY f x i (Df i x)) ->
  (forall i x, A x -> has_norm_partial_derivative NY (Df i) x i (p i x)) ->
  (forall x, A x -> g x = \sum_i p i x) ->
  is_laplacian A f g.
Proof.
move=> hf hDf hp hg; split=> // x hx.
have hInt y : A y -> norm_domain_interior N A y.
  by move=> hy; exact: ((norm_class_continuous hf) y hy).1.
have h0 y : A y -> has_norm_iterated_directional NY A f [::] y (f y).
  by move=> hy; split.
have h1 i y : A y -> has_norm_iterated_directional NY A f [:: e i] y (Df i y).
  move=> hy.
  exact: (iterated_directional_partial_step h0 (hInt y hy) (hDf i y hy)).
exists (fun i => p i x); split; last exact: hg.
move=> i.
exact: (iterated_directional_partial_step (h1 i) (hInt x hx) (hp i x hx)).
Qed.

(** Source for [laplacian_unique]: Federer 5.2.10, p. 545. The value
    Lap f(x) is determined at every point x of A. *)
Lemma laplacian_unique (A : X -> Prop) (f g g' : X -> Y) :
  is_laplacian A f g -> is_laplacian A f g' -> forall x, A x -> g x = g' x.
Proof.
move=> [_ hg] [_ hg'] x hx.
have [p [hp ->]] := hg x hx.
have [p' [hp' ->]] := hg' x hx.
apply: eq_bigr=> i _.
exact (norm_iterated_directional_unique hNY (hp i) (hp' i)).
Qed.

(** Source for [laplacian_rescale]: Federer 5.2.10, p. 545. If
    f' = c f on A, then Lap f' = c Lap f on A. *)
Lemma laplacian_rescale (A : X -> Prop) (f f' g : X -> Y) (c : R) :
  (forall x, A x -> f' x = c *: f x) ->
  is_laplacian A f g -> is_laplacian A f' (fun x => c *: g x).
Proof.
move=> hf' [hf hg]; split.
  apply: (norm_class_domain_agreement (fun x hx => Logic.eq_sym (hf' x hx))).
  exact: norm_class_scale.
move=> x hx; have [p [hp ->]] := hg x hx.
exists (fun i => c *: p i); split; last by rewrite scaler_sumr.
by move=> i; exact: (iterated_directional_rescale hf' (hp i)).
Qed.

(** Source for [laplacian_value_agreement]: Federer 5.2.10, p. 545.
    Only the values of Lap f on A are specified. *)
Lemma laplacian_value_agreement (A : X -> Prop) (f g g' : X -> Y) :
  (forall x, A x -> g x = g' x) -> is_laplacian A f g -> is_laplacian A f g'.
Proof.
move=> hgg [hf hg]; split=> // x hx.
by have [p [hp hgx]] := hg x hx; exists p; rewrite -hgg.
Qed.

(** Source for [laplacian_function_agreement]: Federer 5.2.10, p. 545.
    The Laplacian on A depends only on the values on A. *)
Lemma laplacian_function_agreement (A : X -> Prop) (f f' g : X -> Y) :
  (forall x, A x -> f' x = f x) -> is_laplacian A f g -> is_laplacian A f' g.
Proof.
move=> hff h.
have h1 : forall x, A x -> f' x = 1 *: f x by move=> x hx; rewrite scale1r hff.
have h2 := laplacian_rescale h1 h.
by apply: (laplacian_value_agreement _ h2)=> x _; rewrite scale1r.
Qed.

(** Source for [iterated_laplacian_rescale]: Federer 5.2.10,
    pp. 545-546. If f' = c f on A, then Lap^k f' = c Lap^k f on A. *)
Lemma iterated_laplacian_rescale (k : nat) (A : X -> Prop) (f f' g : X -> Y)
    (c : R) :
  (forall x, A x -> f' x = c *: f x) ->
  is_iterated_laplacian k A f g ->
  is_iterated_laplacian k A f' (fun x => c *: g x).
Proof.
elim: k f f' g=> [|k IH] f f' g /= hf'.
  by move=> hg x hx; rewrite hg // hf'.
move=> [h [hh hk]].
exists (fun x => c *: h x); split; first exact: laplacian_rescale hf' hh.
by apply: IH hk=> x _.
Qed.

(** Source for [iterated_laplacian_value_agreement]: Federer 5.2.10,
    pp. 545-546. Only the values of Lap^k f on A are specified. *)
Lemma iterated_laplacian_value_agreement (k : nat) (A : X -> Prop)
    (f g g' : X -> Y) :
  (forall x, A x -> g x = g' x) ->
  is_iterated_laplacian k A f g -> is_iterated_laplacian k A f g'.
Proof.
elim: k f=> [|k IH] f hgg /=; first by move=> h x hx; rewrite -hgg ?h.
by move=> [h [hh hk]]; exists h; split=> //; exact: IH hk.
Qed.

(** Source for [iterated_laplacian_function_agreement]: Federer 5.2.10,
    pp. 545-546. Lap^k f on A depends only on the values of f on A. *)
Lemma iterated_laplacian_function_agreement (k : nat) (A : X -> Prop)
    (f f' g : X -> Y) :
  (forall x, A x -> f' x = f x) ->
  is_iterated_laplacian k A f g -> is_iterated_laplacian k A f' g.
Proof.
move=> hff hk.
have h1 : forall x, A x -> f' x = 1 *: f x by move=> x hx; rewrite scale1r hff.
apply: (iterated_laplacian_value_agreement _
  (iterated_laplacian_rescale h1 hk)).
by move=> x _; rewrite scale1r.
Qed.

(** Source for [iterated_laplacian_unique]: Federer 5.2.10,
    pp. 545-546. The value Lap^k f(x) is determined for x in A. *)
Lemma iterated_laplacian_unique (k : nat) (A : X -> Prop) (f g g' : X -> Y) :
  is_iterated_laplacian k A f g -> is_iterated_laplacian k A f g' ->
  forall x, A x -> g x = g' x.
Proof.
elim: k f g g'=> [|k IH] f g g' /=; first by move=> h h' x hx; rewrite h ?h'.
move=> [h [hh hk]] [h' [hh' hk']].
have hE := laplacian_unique hh hh'.
apply: (IH h')=> //.
by apply: (iterated_laplacian_function_agreement _ hk)=> x hx; rewrite hE.
Qed.

(** Source for [iterated_laplacian_succ]: Federer 5.2.10, pp. 545-546.
    Lap^(k+1) f = Lap (Lap^k f). *)
Lemma iterated_laplacian_succ (k : nat) (A : X -> Prop) (f h g : X -> Y) :
  is_iterated_laplacian k A f h -> is_laplacian A h g ->
  is_iterated_laplacian k.+1 A f g.
Proof.
elim: k f h g=> [|k IH] f h g /=.
  move=> hh hg; exists g; split=> //.
  exact: (laplacian_function_agreement (fun x hx => Logic.eq_sym (hh x hx)) hg).
move=> [h1 [hh1 hk1]] hg; exists h1; split=> //.
exact: IH hk1 hg.
Qed.
End Laplacian.
