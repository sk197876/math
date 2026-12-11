(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 2.8 (lem:K), first paragraph: the trace, symmetric and
    non-negative maps, admissible maps, the condition 2.8(2), and the bound
    |N| <= trace N. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates Hom InnerNorm InnerProductUP InnerProductLaws
  InnerNormInequalities HomInner OperatorNorm HomOperatorNorm
  EuclideanLinearMaps LinearBasis OrthonormalFamilies OrthonormalParseval
  EuclideanStiefelInnerSplitting TraceDefinition GammaIntrinsic
  SymmetricEndomorphisms SymmetricEigenbasis EigenbasisUP RealNormUP
  NormMetric HilbertFormCompactness.
From DPGPR Require Import DgprHomNorms DgprOrthonormalCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormClosure.
Variable R : realType.
Variable V : lmodType R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Local Notation M := (real_norm_metric_space hN).

(** Source for [hsys_norm_closureP]: Kolasiński (2026), 2.7 and proof of
    2.8, closure in Hom(R^(n+1), R^(n+1)) for the norm |.| of 2.1: a point
    of the closure is approximated by points of the set. Supporting lemma. *)
Lemma hsys_norm_closureP (A : set M) (x : M) :
  closure A x <-> forall e, 0 < e -> exists y, A y /\ N (x - y) < e.
Proof.
split=> [hcl e he|h B /nbhs_ballP [e he heB]].
  have [y [hAy hy]] := hcl _ (nbhsx_ballx x e he).
  by exists y; split=> //; move: hy; rewrite ballEmdist.
have [y [hAy hy]] := h e he; exists y; split=> //.
by apply: heB; rewrite ballEmdist.
Qed.

End NormClosure.

Section Admissible.
Variables (R : realType) (n : nat).
Local Notation Z := (R_n R n.+1).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation h2 := (euclidean_two_nonzero R).
Local Notation NZ := (inner_norm hZ).
Local Notation dotZ := (@euclidean_inner_product R n.+1).
Local Notation NH := (hom_norm hZ hZ heZ).

(** Source for [hsys_trace]: Kolasiński (2026), 2.1 and 2.8, trace X for X
    in Hom(R^(n+1), R^(n+1)); Federer 1.4.5 ([trace_Hom]). *)
Definition hsys_trace (X : Hom Z Z) : R :=
  @trace_Hom R h2 Z (Finite.clone 'I_n.+1 _) (@coordinate_basis R n.+1) heZ X.

(** Source for [hsys_traceE]: Kolasiński (2026), proof of 2.8, trace X =
    sum_i X(u_i) • u_i for every orthonormal basis u of R^(n+1); Federer
    1.4.5 and 1.7.5. *)
Lemma hsys_traceE k (u : 'I_k -> Z) (X : Hom Z Z) :
  is_basis u -> orthonormal_family dotZ u ->
  hsys_trace X = \sum_i dotZ (X (u i)) (u i).
Proof.
move=> hu ho; rewrite /hsys_trace.
rewrite (@trace_basis_independent R h2 Z (Finite.clone 'I_n.+1 _)
  (Finite.clone 'I_k _) _ u heZ hu) trace_HomE.
apply: eq_bigr => i _; exact: (orthonormal_basis_inner_coordinate hZ ho hu).
Qed.

(** Source for [hsys_traceD]: Kolasiński (2026), proof of 2.8, additivity
    of the trace; Federer 1.4.5. *)
Lemma hsys_traceD (X Y : Hom Z Z) :
  hsys_trace (X + Y) = hsys_trace X + hsys_trace Y.
Proof. exact: linearD. Qed.

(** Source for [hsys_traceZ]: Kolasiński (2026), proof of 2.8, homogeneity
    of the trace; Federer 1.4.5. *)
Lemma hsys_traceZ (c : R) (X : Hom Z Z) :
  hsys_trace (c *: X) = c * hsys_trace X.
Proof. by rewrite /hsys_trace linearZ. Qed.

(** Source for [hsys_symmetric]: Kolasiński (2026), 2.8, X is symmetric:
    X(x) • y = x • X(y) for x, y in R^(n+1). *)
Definition hsys_symmetric (X : Hom Z Z) :=
  forall x y, dotZ (X x) y = dotZ x (X y).

(** Source for [hsys_nonnegative]: Kolasiński (2026), 2.8(1), first
    condition: X w • w >= 0 for w in R^(n+1). *)
Definition hsys_nonnegative (X : Hom Z Z) := forall w, 0 <= dotZ (X w) w.

(** Source for [hsys_inner_map_bound]: Kolasiński (2026), proof of 2.8,
    |X(x) • y| <= |X| |x| |y|, by 2.1 (||X|| <= |X|) and Federer 1.7.1,
    1.7.6. Supporting lemma. *)
Lemma hsys_inner_map_bound (X : Hom Z Z) (x y : Z) :
  `|dotZ (X x) y| <= NH X * NZ x * NZ y.
Proof.
apply: le_trans (inner_cauchy hZ (X x) y) _.
apply: ler_wpM2r; first exact: inner_norm_nonnegative.
apply: le_trans (linear_operator_norm_bound hZ hZ heZ (hom_as_linear X) x) _.
apply: ler_wpM2r; first exact: inner_norm_nonnegative.
exact: (hom_operator_norm_comparison hZ hZ heZ X).1.
Qed.

(** Source for [hsys_symmetric_eigenbasis]: Kolasiński (2026), proof of
    2.8, eigenvalues of a symmetric map; Federer 1.7.3
    ([symmetric_orthonormal_eigenbasis]). *)
Lemma hsys_symmetric_eigenbasis (X : Hom Z Z) : hsys_symmetric X ->
  exists u : 'I_n.+1 -> Z, exists lam : 'I_n.+1 -> R,
    is_orthonormal_eigenbasis dotZ (hom_as_linear X) u lam.
Proof.
move=> hX; have hf : is_symmetric_endomorphism dotZ (hom_as_linear X).
  by move=> x y; rewrite !hom_as_linearE.
have [u [lam hu]] := symmetric_orthonormal_eigenbasis hZ hf heZ.
by exists u, lam.
Qed.

(** Source for [hsys_hom_norm_le_trace]: Kolasiński (2026), proof of 2.8,
    first paragraph: |N| <= trace N for symmetric non-negative N; with the
    eigenvalues mu_i >= 0, |N|^2 = sum_i mu_i^2 <= (sum_i mu_i)^2. *)
Lemma hsys_hom_norm_le_trace (X : Hom Z Z) :
  hsys_symmetric X -> hsys_nonnegative X -> NH X <= hsys_trace X.
Proof.
move=> hs hp; have [u [lam hu]] := hsys_symmetric_eigenbasis hs.
have hub := eigenbasis_basis hu; have huo := eigenbasis_orthonormal hu.
have hue i : X (u i) = lam i *: u i.
  by rewrite -hom_as_linearE (eigenbasis_eigenvalue hu).
have hlam i : 0 <= lam i.
  have := hp (u i).
  by rewrite hue (dgpr_innerZl hZ) (orthonormal_diagonal huo) mulr1.
have htr : hsys_trace X = \sum_i lam i.
  rewrite (hsys_traceE X hub huo); apply: eq_bigr => i _.
  by rewrite hue (dgpr_innerZl hZ) (orthonormal_diagonal huo) mulr1.
rewrite htr; apply: dgpr_sqr_le; first exact: sumr_ge0.
rewrite (dgpr_hom_norm_sqr hZ hZ heZ X hub huo).
have -> : \sum_j dotZ (X (u j)) (X (u j)) = \sum_j lam j ^+ 2.
  apply: eq_bigr => j _.
  rewrite hue (dgpr_innerZl hZ) (dgpr_innerZr hZ).
  by rewrite (orthonormal_diagonal huo) mulr1 expr2.
rewrite expr2 mulr_suml; apply: ler_sum => i _.
rewrite expr2; apply: ler_wpM2l => //.
rewrite (bigD1 i) //= lerDl; apply: sumr_ge0 => j _; exact: hlam.
Qed.

(** Source for [hsys_admissible]: Kolasiński (2026), proof of 2.8, first
    paragraph: N is admissible if N is symmetric, N w • w >= 0 for w in
    R^(n+1), and trace N = 1. *)
Definition hsys_admissible (N : Hom Z Z) :=
  [/\ hsys_symmetric N, hsys_nonnegative N & hsys_trace N = 1].

(** Source for [hsys_condition_KS]: Kolasiński (2026), 2.8(2): X w • w >=
    kappa^(-2) (|w|^2 - N w • w) for w in R^(n+1). *)
Definition hsys_condition_KS (kappa : R) (X N : Hom Z Z) :=
  forall w, kappa ^- 2 * (dotZ w w - dotZ (N w) w) <= dotZ (X w) w.

(** Source for [hsys_distortion_admissible]: Kolasiński (2026), proof of
    2.8, third paragraph: X is symmetric, X w • w >= 0, trace X = 1, and
    2.8(2) holds for some admissible N. The proof of 2.8 shows that every
    member of Psi_kappa has these properties. *)
Definition hsys_distortion_admissible (kappa : R) (X : Hom Z Z) :=
  [/\ hsys_symmetric X, hsys_nonnegative X, hsys_trace X = 1 &
    exists N, hsys_admissible N /\ hsys_condition_KS kappa X N].

End Admissible.
