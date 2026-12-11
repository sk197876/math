(** Federer (1969), 5.2.9, p. 545: the parameter space for the
    differentiation under the integral sign in
      int_{S^(m-1)} phi(w_1) T(<w, R(x)>) dH^(m-1) w.
    The integrand is regarded as a function of the pair (y, w) in
    R^q x R^m = R^(q+m) (2.6.5, p. 120), defined on the open set of
    pairs with y in an open set U and w <> 0. This file contains the
    block identities, the openness of this set, the continuity of the
    sections w |-> Psi(y, w) and the compactness of
    {y} x S^(m-1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology normedtype lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct InnerNorm
  InnerMetric HilbertFormCompactness EuclideanCoordinateMetric NormClassOneUP
  NormClassZeroTopology ConcatenatedFamilies EuclideanBlockCoordinates
  EuclideanBlockLinear EuclideanBlockHomDifference NormDirectionalLimitation
  EssentialKernelHigherDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereBlock.
Variable R : realType.
Variables q m : nat.
Local Notation Y := (R_n R q).
Local Notation X := (R_n R m).
Local Notation Z := (R_n R (q + m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R q)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R (q + m))).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R q)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNZ := (inner_norm_real_norm
  (@euclidean_inner_productP R (q + m))).
Local Notation S := ([set u : X | NX u = 1]).
Local Notation punctured := (fun w : X => is_true (w != 0)).

(** Source for [block_pair]: the point (y, w) of R^q x R^m as a
    point of R^(q+m), Federer 2.6.5, p. 120. *)
Definition block_pair (y : Y) (w : X) : Z := @euclidean_block_join R q m (y, w).

(** Source for [block_first]: the first factor of the
    identification R^(q+m) = R^q x R^m, Federer 2.6.5, p. 120. *)
Definition block_first (z : Z) : Y := (@euclidean_block_split R q m z).1.

(** Source for [block_last]: the second factor of the
    identification R^(q+m) = R^q x R^m, Federer 2.6.5, p. 120. *)
Definition block_last (z : Z) : X := (@euclidean_block_split R q m z).2.

(** Source for [block_pair_first]: Federer 2.6.5, p. 120. *)
Lemma block_pair_first y w : block_first (block_pair y w) = y.
Proof. by rewrite /block_first /block_pair euclidean_block_joinK. Qed.

(** Source for [block_pair_last]: Federer 2.6.5, p. 120. *)
Lemma block_pair_last y w : block_last (block_pair y w) = w.
Proof. by rewrite /block_last /block_pair euclidean_block_joinK. Qed.

(** Source for [block_pair_split]: Federer 2.6.5, p. 120. *)
Lemma block_pair_split z : block_pair (block_first z) (block_last z) = z.
Proof.
rewrite /block_pair /block_first /block_last -surjective_pairing.
exact: euclidean_block_splitK.
Qed.

(** Source for [block_pair_add]: linearity of the identification
    of Federer 2.6.5, p. 120. *)
Lemma block_pair_add y y' w w' :
  block_pair (y + y') (w + w') = block_pair y w + block_pair y' w'.
Proof.
have h := @euclidean_block_join_linear R q m 1 (y, w) (y', w').
by rewrite !scale1r in h; exact: h.
Qed.

(** Source for [block_pair_scale]: linearity of the identification
    of Federer 2.6.5, p. 120. *)
Lemma block_pair_scale t y w :
  block_pair (t *: y) (t *: w) = t *: block_pair y w.
Proof.
have h0 : @euclidean_block_join R q m (0, 0) = 0.
  have h1 := @euclidean_block_join_linear R q m (-1) (0, 0) (0, 0).
  by rewrite !scaleN1r !addNr in h1; exact: h1.
have h := @euclidean_block_join_linear R q m t (y, w) (0, 0).
by rewrite h0 !addr0 in h; exact: h.
Qed.

(** Source for [block_pair_sub]: Federer 2.6.5, p. 120. *)
Lemma block_pair_sub y y' w w' :
  block_pair y w - block_pair y' w' = block_pair (y - y') (w - w').
Proof.
by rewrite -!scaleN1r block_pair_add block_pair_scale.
Qed.

(** Source for [block_pair_norm_sqr]: the Euclidean norm on
    R^(q+m) = R^q x R^m, Federer 2.6.5, p. 120:
    |(y, w)|^2 = |y|^2 + |w|^2. *)
Lemma block_pair_norm_sqr y w :
  NZ (block_pair y w) ^+ 2 = NY y ^+ 2 + NX w ^+ 2.
Proof.
rewrite !inner_norm_sqr /block_pair.
exact: (@euclidean_block_join_inner R q m (y, w) (y, w)).
Qed.

(** Source for [block_pair_first_norm]: |y| <= |(y, w)|,
    supporting Federer 5.2.9, p. 545. *)
Lemma block_pair_first_norm y w : NY y <= NZ (block_pair y w).
Proof.
have h := block_pair_norm_sqr y w.
have hy := inner_norm_nonnegative (@euclidean_inner_productP R q) y.
have hw := inner_norm_nonnegative (@euclidean_inner_productP R m) w.
have hz := inner_norm_nonnegative (@euclidean_inner_productP R (q + m))
  (block_pair y w).
nra.
Qed.

(** Source for [block_pair_last_norm]: |w| <= |(y, w)|,
    supporting Federer 5.2.9, p. 545. *)
Lemma block_pair_last_norm y w : NX w <= NZ (block_pair y w).
Proof.
have h := block_pair_norm_sqr y w.
have hy := inner_norm_nonnegative (@euclidean_inner_productP R q) y.
have hw := inner_norm_nonnegative (@euclidean_inner_productP R m) w.
have hz := inner_norm_nonnegative (@euclidean_inner_productP R (q + m))
  (block_pair y w).
nra.
Qed.

(** Source for [block_pair_first_zero_norm]: |(y, 0)| = |y|,
    Federer 2.6.5, p. 120. *)
Lemma block_pair_first_zero_norm y : NZ (block_pair y 0) = NY y.
Proof.
apply: (inner_norm_value _ (inner_norm_nonnegative _ y)).
rewrite -(inner_norm_sqr (@euclidean_inner_productP R (q + m))).
rewrite block_pair_norm_sqr.
by rewrite (inner_norm0 (@euclidean_inner_productP R m)) expr0n addr0.
Qed.

(** Source for [block_pair_last_zero_norm]: |(0, w)| = |w|,
    Federer 2.6.5, p. 120. *)
Lemma block_pair_last_zero_norm w : NZ (block_pair 0 w) = NX w.
Proof.
apply: (inner_norm_value _ (inner_norm_nonnegative _ w)).
rewrite -(inner_norm_sqr (@euclidean_inner_productP R (q + m))).
rewrite block_pair_norm_sqr.
by rewrite (inner_norm0 (@euclidean_inner_productP R q)) expr0n add0r.
Qed.

(** Source for [block_pair_basis_shift]: Federer 2.6.5, p. 120:
    (y + t e_i, w) = (y, w) + t e_(i) in R^(q+m). *)
Lemma block_pair_basis_shift y w (i : 'I_q) (t : R) :
  block_pair (y + t *: @coordinate_basis R q i) w =
    block_pair y w + t *: @coordinate_basis R (q + m) (lshift m i).
Proof.
rewrite euclidean_block_basis_left -/(block_pair _ _).
by rewrite -block_pair_scale scaler0 -block_pair_add addr0.
Qed.

Variable U : Y -> Prop.
Hypothesis hU : forall y, U y -> norm_domain_interior NY U y.

(** Source for [block_domain]: the open set of pairs (y, w) with
    y in U and w <> 0, on which the integrand of Federer 5.2.9,
    p. 545, is of class infinity. *)
Definition block_domain (z : Z) : Prop :=
  U (block_first z) /\ block_last z != 0.

(** Source for [block_pair_domain]: Federer 5.2.9, p. 545. *)
Lemma block_pair_domain y w : U y -> w != 0 -> block_domain (block_pair y w).
Proof.
by move=> hy hw; rewrite /block_domain block_pair_first block_pair_last.
Qed.

(** Source for [block_domain_interior]: the set of pairs (y, w)
    with y in U and w <> 0 is open, supporting Federer 5.2.9,
    p. 545. *)
Lemma block_domain_interior z :
  block_domain z -> norm_domain_interior NZ block_domain z.
Proof.
move=> [hy hw].
have [r [hr hBall]] := hU hy.
have hw0 : 0 < NX (block_last z) by rewrite inner_norm_gt0.
exists (Num.min r (NX (block_last z))); split; first by rewrite lt_min hr hw0.
move=> h; rewrite lt_min=> /andP [hhr hhw].
rewrite -(block_pair_split z) -(block_pair_split h) -block_pair_add.
apply: block_pair_domain.
- apply: hBall; apply: le_lt_trans hhr.
  rewrite -{2}(block_pair_split h); exact: block_pair_first_norm.
- apply/eqP=> he.
  have hb : block_last z = - block_last h.
    by apply/eqP; rewrite -subr_eq0 opprK he.
  have hle : NX (block_last h) <= NZ h.
    rewrite -{2}(block_pair_split h); exact: block_pair_last_norm.
  move: hhw; rewrite hb (inner_normN (@euclidean_inner_productP R m)).
  by rewrite ltNge hle.
Qed.

Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.

(** Source for [block_section_class_zero]: Federer 5.2.9, p. 545.
    If Psi is continuous on the set of pairs (y, w) with y in U and
    w <> 0, then for y in U the section w |-> Psi(y, w) is
    continuous on R^m - {0}. *)
Lemma block_section_class_zero (Psi : Z -> V) y :
  norm_class_zero NZ NV block_domain Psi -> U y ->
  norm_class_zero NX NV punctured (fun w => Psi (block_pair y w)).
Proof.
move=> hPsi hy a ha; split.
  exact: (essential_kernel_punctured_interior hNX).
move=> e he.
have [_ hc] := hPsi _ (block_pair_domain hy ha).
have [d [hd hClose]] := hc e he.
exists d; split=> // h hah hh.
have hShift : block_pair y (a + h) =
    block_pair y a + (block_pair y (a + h) - block_pair y a).
  by rewrite addrCA subrr addr0.
have hD : NZ (block_pair y (a + h) - block_pair y a) < d.
  by rewrite block_pair_sub subrr addrAC subrr add0r block_pair_last_zero_norm.
rewrite hShift; apply: hClose=> //.
by rewrite -hShift; apply: block_pair_domain.
Qed.

(** Source for [block_section_compact]: the set {y} x S^(m-1) is
    compact (2.5.10, p. 101; continuity of w |-> (y, w)),
    supporting Federer 5.2.9, p. 545. *)
Lemma block_section_compact (y : Y) :
  compact [set z : real_norm_metric_space hNZ |
    ((fun w : X => block_pair y w) @` S) z].
Proof.
have hS := @finite_norm_unit_sphere_compact R X NX hNX m
  (@coordinate_basis R m) (@coordinate_basisP R m).
have hCont : continuous (fun w : real_norm_metric_space hNX =>
    (block_pair y w : real_norm_metric_space hNZ)).
  move=> a.
  have hZero : norm_class_zero NX NZ (fun _ => True)
      (fun w : X => block_pair y w).
    move=> b _; split.
      by exists 1; split=> //; exact: ltr01.
    move=> e he; exists e; split=> // h _ hh.
    by rewrite block_pair_sub subrr addrAC subrr add0r
      block_pair_last_zero_norm.
  exact: (@norm_class_zero_continuous_at R X Z NX NZ hNX hNZ _ _ a hZero
    Logic.I).
have hW : {within [set x : real_norm_metric_space hNX | NX x = 1],
    continuous (fun w : real_norm_metric_space hNX =>
      (block_pair y w : real_norm_metric_space hNZ))}.
  exact: continuous_subspaceT.
have hC := continuous_compact hW hS.
move: hC; congr compact; apply/seteqP; split=> z //=.
Qed.
End SphereBlock.
