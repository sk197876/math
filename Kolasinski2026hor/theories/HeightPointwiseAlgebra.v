(** MK2, Lemma 4.7. Combine the cutoff estimate, the first
    shape term and the geometric tail with the test differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Lemma mk2_height_pointwise_algebra (R : realType) (phi A k d z h t u w b V : R)
    (n m : nat) :
  0<=k -> 0<=d -> 0<=z -> 0<=h -> k*d<1 -> `|phi|<=1 ->
  z^+2<=V ->
  t = u+phi^+2*(V-w) ->
  `|u|<=2*A*`|phi|*d*z ->
  `|b|<=h*d+n%:R*k*d*z ->
  `|w-b|<=m%:R*(k*d)^+2/(1-k*d) ->
  phi^+2*z^+2 <= t+`|phi|*d*z*(2*A+n%:R*k)+phi^+2*h*d+
    m%:R*k^+2*d^+2/(1-k*d).
Proof.
move=> hk hd hz hh hkd hPhi hV ht hCut hFirst hTail.
pose rho := k*d.
pose C := m%:R*rho^+2/(1-rho).
have hZ : 0<1-rho by rewrite subr_gt0.
have hC : 0<=C := divr_ge0 (mulr_ge0 (ler0n R m) (sqr_ge0 rho)) (ltW hZ).
have hP0 : 0<=phi^+2 := sqr_ge0 phi.
have hP1 : phi^+2<=`|phi|.
  have hSquare := ler_wpM2r (normr_ge0 phi) hPhi.
  by rewrite mul1r -expr2 -normrX (ger0_norm (sqr_ge0 phi)) in hSquare.
have hP2 : phi^+2<=1 := le_trans hP1 hPhi.
have hW : w <= h*d+n%:R*k*d*z+C.
  have he := ler_normD b (w-b); rewrite addrC subrK in he.
  apply: le_trans (ler_norm w) (le_trans he _).
  exact: lerD hFirst hTail.
have hWN := ler_wpM2l hP0 hW.
have hV' := ler_wpM2l hP0 hV.
have hu : -u<=2*A*`|phi|*d*z.
  apply: le_trans (ler_norm (-u)) _.
  by rewrite normrN.
have hc := ler_wpM2r hC hP2.
have hK0 : 0<=n%:R*k*d*z by rewrite !mulr_ge0 ?ler0n.
have hk' := ler_wpM2r hK0 hP1.
have hR : C=m%:R*k^+2*d^+2/(1-k*d) by rewrite /C /rho exprMn mulrA.
rewrite -hR.
nra.
Qed.
