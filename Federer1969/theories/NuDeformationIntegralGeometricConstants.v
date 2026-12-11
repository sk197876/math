(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    Combine the degree-dependent estimates into one fixed scale bound. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal ring.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricConstants.
Variable R : realType.
Variable n : nat.
Local Notation bin p := ((3 * 'C(n,(p%N)))%:R : R).
Local Notation scale p := ((n%:R ^+ p%N)%R : R).
Local Notation A p := (scale p * bin p) (p in scope nat_scope).
Local Notation hScale := (2 * Num.sqrt n%:R : R).
Local Notation B j := (hScale * (A j.+1 + A j)).

(** Source for [nu_geometric_scalar_bound]: the two degree constants
    in Federer 4.2.13, p. 410, give a single uniform mass bound. *)
Lemma nu_geometric_scalar_bound j (eps : R) (t u v w z : \bar R) :
  (0 < eps)%R -> (0 <= t)%E -> (0 <= u)%E -> (0 <= v)%E ->
  (w <= (bin j.+1)%:E * u)%E -> (z <= (bin j)%:E * v)%E ->
  ((scale j.+1)%:E * ((bin j.+1)%:E * t) +
    (hScale * eps * scale j.+1)%:E * w +
    (hScale * eps * scale j)%:E * z <=
    (1 + A j.+1)%:E * t + (eps * B j)%:E * (u + v))%E.
Proof.
move=> heps ht hu hv hW hZ.
have hA p : 0 <= A p by rewrite mulr_ge0 ?exprn_ge0 ?ler0n.
have hS : 0 <= hScale by rewrite mulr_ge0 ?sqrtr_ge0 // ler0n.
have hEp := ltW heps.
have hCoeff p : (0 <= (hScale * eps * scale p)%:E)%E.
  rewrite lee_fin; apply: mulr_ge0.
    exact: mulr_ge0 hS hEp.
  by rewrite exprn_ge0 ?ler0n.
apply: le_trans (leeD (leeD (lexx _) (lee_wpmul2l (hCoeff j.+1) hW))
  (lee_wpmul2l (hCoeff j) hZ)) _.
rewrite !muleA -!EFinM.
have e p : hScale * eps * scale p * bin p = eps * (hScale * A p).
  by ring.
rewrite !e -addeA.
apply: leeD.
  have hLead : ((A j.+1)%:E <= (1 + A j.+1)%:E)%E.
    by rewrite lee_fin lerDr ler01.
  exact: (@lee_wpmul2r R t ht _ _ hLead).
have hE p : (A p <= A j.+1 + A j) ->
    (eps * (hScale * A p) <= eps * B j).
  move=> hp; exact: (ler_wpM2l hEp (ler_wpM2l hS hp)).
have h1 : ((eps * (hScale * A j.+1))%:E <= (eps * B j)%:E)%E.
  rewrite lee_fin; apply: hE.
  by rewrite lerDl hA.
have h2' : ((eps * (hScale * A j))%:E <= (eps * B j)%:E)%E.
  rewrite lee_fin; apply: hE.
  by rewrite lerDr hA.
apply: le_trans (leeD (lee_wpmul2r hu h1) (lee_wpmul2r hv h2')) _.
by rewrite -(ge0_muleDr _ hu hv) ?lee_fin.
Qed.

End NuGeometricConstants.
