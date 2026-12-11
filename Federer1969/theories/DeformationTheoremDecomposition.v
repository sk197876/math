(** Federer (1969), 4.2.9, p. 407: the currents S, Q, P of the proof
    of the deformation theorem for eps = 1 and a fixed translation
    vector a, and the conclusion (1), T = P + Q + dS, together with
    dP = (sigma_(m-1) o tau_a)#w dT.  With m = j + 1, v = v_m and
    w = v_j (DeformationTheoremWeight.v), Federer defines
      S_i = H_v(sigma_i o tau_a, sigma_(i+1) o tau_a)T  (m <= i < n),
      S_n = H_v(sigma_n o tau_a, sigma_n)T,
      Q_i = H_w(sigma_i o tau_a, sigma_(i+1) o tau_a)dT (m-1 <= i < n),
      Q_n = H_w(sigma_n o tau_a, sigma_n)dT,
      S = sum_(i=m)^n S_i,  Q = sum_(i=m-1)^n Q_i,
      P = [(sigma_m o tau_a)#v T] - Q_(m-1);
    here g_i = sigma_i o tau_a for i <= n and g_(n+1) = sigma_n is the
    identity, so that S_i and Q_i are uniformly H(g_i, g_(i+1)).  In
    case m = 0 (p. 408), P = (sigma_0 o tau_a)#v T, Q = 0 and S as
    above; Federer prints "P = (u_0 o tau_a)#v T", a misprint for
    sigma_0 o tau_a (u_0 is real valued).

    The hypotheses on a are those of p. 406: T is (u_m o tau_a)
    admissible in degree m and dT is (u_(m-1) o tau_a) admissible in
    degree m - 1 (||T||{u_m o tau_a = 0} = 0, ||T||((u_m o tau_a)^-m)
    < oo, and the same for dT); see DeformationTheoremAdmissible.v.
    Also n > 0 and m <= n; the cases n = 0 and m > n are treated
    separately. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws CurrentDomain CurrentSpaces
  CurrentBoundary CurrentBoundarySquared NormalCurrentsUP
  CubicalSkeleton CubicalRetraction AdmissibleDeformationUP
  AdmissibleDeformationCurrentFacts AdmissibleDeformationEndpoints
  DeformationTheoremWeight DeformationTheoremAdmissible.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [deformation_zmod_split]: supporting lemma for the
    decomposition (1) T = P + Q + dS of Federer 4.2.9, p. 406: in every
    abelian group, t - p = b + q implies t = (p - s) + (s + q) + b. *)
Lemma deformation_zmod_split (V : zmodType) (t p b s q : V) :
  t - p = b + q -> t = p - s + (s + q) + b.
Proof.
move=> h; rewrite addrA subrK -addrA [q + b]addrC -h.
by rewrite addrC subrK.
Qed.

(** Source for [deformation_zmod_cancel]: supporting lemma for the
    formula for dP in Federer 4.2.9, p. 407: in every abelian group,
    x - y = z + w and w = 0 imply x - z = y. *)
Lemma deformation_zmod_cancel (V : zmodType) (x y z w : V) :
  x - y = z + w -> w = 0 -> x - z = y.
Proof. by move=> h hw; rewrite hw addr0 in h; rewrite -h opprB addrC subrK.
Qed.

(** Source for [deformation_zmod_add]: supporting lemma for the
    decomposition (1) of Federer 4.2.9, p. 406: in every abelian group,
    x - y = z implies x = y + z. *)
Lemma deformation_zmod_add (V : zmodType) (x y z : V) :
  x - y = z -> x = y + z.
Proof. by move=> h; rewrite -h addrC subrK. Qed.

Section DeformationTheoremDecomposition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd j T := (@current_boundary R h2 n j Full hFull T).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation v := (@deformation_weight R n).
Implicit Types (a : X) (i j k p : nat).

(** Source for [deformation_chain]: the sum
    sum_(i=k)^n H_v_k(g_i, g_(i+1))T; S = sum_(i=m)^n S_i and
    Q = sum_(i=m-1)^n Q_i of Federer 4.2.9, p. 407, are its values for
    (k, T) = (m, T) and (m - 1, dT). *)
Definition deformation_chain k a p (T : C p) : C (1 + p) :=
  \sum_(k <= i < n.+1) deformation_step k i a T.

(** Source for [deformation_homotopy_part]: the current
    S = sum_(i=m)^n S_i in N_(m+1)(R^n) of Federer 4.2.9, pp. 407-408
    (for every m >= 0). *)
Definition deformation_homotopy_part m a (T : C m) : C (1 + m) :=
  deformation_chain m a T.

(** Source for [deformation_boundary_part]: the current
    Q = sum_(i=m-1)^n Q_i in N_m(R^n) of Federer 4.2.9, p. 407, for
    T in N_m(R^n) with m = j + 1. *)
Definition deformation_boundary_part j a (T : C j.+1) : C (1 + j) :=
  deformation_chain j a (bd j T).

(** Source for [deformation_skeleton_part]: the current
    P = [(sigma_m o tau_a)#v T] - Q_(m-1) in N_m(R^n) of Federer 4.2.9,
    p. 407, for m = j + 1. *)
Definition deformation_skeleton_part j a (T : C j.+1) : C j.+1 :=
  deformation_push j.+1 j.+1 a T - deformation_step j j a (bd j T).

(** Source for [deformation_skeleton_part_zero]: the current
    P = (sigma_0 o tau_a)#v T of Federer 4.2.9, p. 408, case m = 0
    (printed "(u_0 o tau_a)#v T", a misprint). *)
Definition deformation_skeleton_part_zero a (T : C 0%N) : C 0%N :=
  deformation_push 0 0 a T.

Hypothesis hn : (0 < n)%N.

(** Source for [deformation_current_admissible]: T is v admissible,
    v = (u_m o tau_a)/n, m = j + 1: "T are v admissible", Federer
    4.2.9, p. 406, since dT is also v admissible (w <= v). *)
Lemma deformation_current_admissible j a (T : C j.+1) :
  is_admissible_degree_current (fun x => u j.+1 (x + a)) T ->
  is_admissible_degree_current (fun x => u j (x + a)) (bd j T) ->
  is_admissible_current (v j.+1 a) T.
Proof.
move=> hTa hBa; split; first exact: deformation_degree_admissible hn _ hTa.
exact: deformation_degree_admissible hn (leqnSn _) hBa.
Qed.

(** Source for [deformation_boundary_admissible]: dT is w admissible,
    w = (u_(m-1) o tau_a)/n, m = j + 1: "dT are w admissible",
    Federer 4.2.9, p. 406 (ddT = 0 when m - 1 > 0). *)
Lemma deformation_boundary_admissible j a (T : C j.+1) :
  is_admissible_degree_current (fun x => u j (x + a)) (bd j T) ->
  is_admissible_current (v j a) (bd j T).
Proof.
case: j T=> [|j] T hBa /=; first exact: deformation_degree_admissible hn _ hBa.
split; first exact: deformation_degree_admissible hn _ hBa.
by rewrite current_boundary_squared; exact: admissible_degree_current_zero.
Qed.

(** Source for [deformation_telescope]: for m = j + 1 <= n,
      T - (g_m)#v T = dS + sum_(i=m)^n Q_i,
    by the homotopy formulae for H_v (4.2.2, pp. 397-398), the identity
    sigma_n#v T = T and H_v(g_i, g_(i+1))dT = H_w(g_i, g_(i+1))dT for
    i >= m (4.2.2, p. 398), Federer 4.2.9, p. 407. *)
Lemma deformation_telescope j a (T : C j.+1) : (j < n)%N ->
  is_admissible_degree_current (fun x => u j.+1 (x + a)) T ->
  is_admissible_degree_current (fun x => u j (x + a)) (bd j T) ->
  T - deformation_push j.+1 j.+1 a T =
    bd j.+1 (deformation_homotopy_part a T) +
      \sum_(j.+1 <= i < n.+1) deformation_step j i a (bd j T).
Proof.
move=> hjn hTa hBa.
have hT := deformation_current_admissible hTa hBa.
have hBw := deformation_boundary_admissible hBa.
have hBv := admissible_boundary_current hT.
have hId := deformation_push_identity hn hjn hT.
rewrite -{1}hId -(@telescope_sumr _ j.+1 n.+1
  (fun i => deformation_push j.+1 i a T)) ?leqW //.
rewrite /deformation_homotopy_part /deformation_chain linear_sum -big_split.
apply: eq_big_nat=> i /andP [hmi hin].
rewrite (deformation_homotopy hn hjn hmi hin hT).
congr (_ + _).
by rewrite (deformation_step_independent hn hjn (ltnW hjn) hmi (ltnW hmi) hin
  hBv hBw).
Qed.

(** Source for [deformation_decomposition]: conclusion (1) of Federer
    4.2.9, p. 406, T = P + Q + dS, in case m = j + 1 > 0, from
    dS + Q - Q_(m-1) = T - (sigma_m o tau_a)#v T, p. 407. *)
Theorem deformation_decomposition j a (T : C j.+1) : (j < n)%N ->
  is_admissible_degree_current (fun x => u j.+1 (x + a)) T ->
  is_admissible_degree_current (fun x => u j (x + a)) (bd j T) ->
  T = deformation_skeleton_part a T + deformation_boundary_part a T +
    bd j.+1 (deformation_homotopy_part a T).
Proof.
move=> hjn hTa hBa.
have hQ : deformation_boundary_part a T = deformation_step j j a (bd j T) +
    \sum_(j.+1 <= i < n.+1) deformation_step j i a (bd j T).
  rewrite /deformation_boundary_part /deformation_chain big_ltn //.
  exact: leqW hjn.
rewrite /deformation_skeleton_part hQ.
exact: deformation_zmod_split (deformation_telescope hjn hTa hBa).
Qed.

(** Source for [deformation_skeleton_part_boundary]: dP = dT - dQ =
    (sigma_(m-1) o tau_a)#w dT, m = j + 1, Federer 4.2.9, p. 407: by
    the homotopy formula for H_w(sigma_(m-1) o tau_a, sigma_m o tau_a)
    and dd = 0, with d[(sigma_m o tau_a)#v T] = (sigma_m o tau_a)#v dT
    = (sigma_m o tau_a)#w dT (4.2.2, pp. 397-398). *)
Theorem deformation_skeleton_part_boundary j a (T : C j.+1) : (j < n)%N ->
  is_admissible_degree_current (fun x => u j.+1 (x + a)) T ->
  is_admissible_degree_current (fun x => u j (x + a)) (bd j T) ->
  bd j (deformation_skeleton_part a T) = deformation_push j j a (bd j T).
Proof.
move=> hjn hTa hBa.
have hT := deformation_current_admissible hTa hBa.
have hBw := deformation_boundary_admissible hBa.
have hBv := admissible_boundary_current hT.
have hlin (A B : C j.+1) : bd j (A - B) = bd j A - bd j B.
  by rewrite linearB.
rewrite /deformation_skeleton_part hlin.
rewrite (deformation_push_boundary hn hjn (leqnn _) (leqW hjn) hT).
rewrite (deformation_push_independent hn hjn (ltnW hjn) (leqnn _) (leqnSn _)
  (leqW hjn) hBv hBw).
move: hjn hTa hBa hT hBw hBv; clear hlin.
case: j T=> [|j] T hjn hTa hBa hT hBw hBv.
  apply: (@deformation_zmod_cancel _ _ _ _ 0); last by [].
  rewrite addr0.
  exact (deformation_homotopy_zero hn (leq0n n) (leqnn 0) (leq0n n) hBw).
apply: deformation_zmod_cancel.
  exact (deformation_homotopy hn (ltnW hjn) (leqnn _) (ltnW hjn) hBw).
by rewrite current_boundary_squared; exact: deformation_step_zero.
Qed.

(** Source for [deformation_decomposition_zero]: conclusion (1) of
    Federer 4.2.9, p. 406, in case m = 0: T = P + dS with
    P = (sigma_0 o tau_a)#v T and Q = 0, p. 408, under
    ||T||{u_0 o tau_a = 0} = 0. *)
Theorem deformation_decomposition_zero a (T : C 0%N) :
  is_admissible_degree_current (fun x => u 0 (x + a)) T ->
  T = deformation_skeleton_part_zero a T +
    bd 0%N (deformation_homotopy_part a T).
Proof.
move=> hTa.
have hT : is_admissible_current (v 0 a) T.
  exact: deformation_degree_admissible hn (leqnn _) hTa.
have hId := deformation_push_identity hn (leq0n n) hT.
apply: deformation_zmod_add.
rewrite /deformation_skeleton_part_zero -{1}hId -(@telescope_sumr _ 0 n.+1
  (fun i => deformation_push 0 i a T)) //.
rewrite /deformation_homotopy_part /deformation_chain linear_sum.
apply: eq_big_nat=> i /andP [_ hin].
exact (deformation_homotopy_zero hn (leq0n n) (leq0n i) hin hT).
Qed.
End DeformationTheoremDecomposition.
