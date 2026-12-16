(** OpenAI (2026), Lemma 2.9. Combination of the signed mass
    and bundle estimates with the physical volume factor. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import ScaledVariation GaussianGeometricError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianBalance.
Variables (R : realType) (m n : nat) (k : R).
Local Notation c := (@aer_variation_constant R m k).
Local Notation geom t d l := (@aer_gaussian_geometric_factor R m k t d l).

(** Source for [aer_gaussian_error_constant]: blueprint
    eq:lt:gaussian-curved. The chart deviation is at most B l. *)
Definition aer_gaussian_error_constant (B : R) :=
  (6 * n%:R+18)*B + 4*k + 2*c.

(** Source for [aer_gaussian_transition_constant]: blueprint
    eq:lt:chart-tail. This coefficient multiplies the weighted
    moment of the majorant of the cut-off derivative. *)
Definition aer_gaussian_transition_constant : R := 4 * n%:R+12.

Variables (d l t : R) (curved : bool).
Local Notation alpha := ((if curved then geom t d l else 0)+6*d).
Local Notation beta := (n%:R*(6*d)).
Local Notation H := (beta+alpha).
Local Notation J := aer_gaussian_transition_constant.

(** Source for [aer_gaussian_combined_error]: blueprint lt:gaussian.
    The integral of the divergence is a, the integral of the
    logarithmic derivative is r and the stress integral is b. *)
Lemma aer_gaussian_combined_error (a r b u v p q : R) :
  0 <= k -> 0 <= l -> 0 <= t -> 0 <= d ->
  0 <= u -> 0 <= v -> 0 <= p -> 0 <= q ->
  `|a+r| <= beta * p+(n%:R*4)*q -> `|a-b| <= alpha * u+12*v ->
  `|r+b| <= H*(u+p) + J*(v+q).
Proof.
move=> kn ln tn dn un vn pn qn h1 h2.
have cn : 0 <= (if curved then geom t d l else 0).
  by case: curved; [exact (aer_gaussian_geometric_positive m kn tn dn ln) | exact: lexx].
have an := addr_ge0 cn (mulr_ge0 (ler0n R 6) dn).
have bn := mulr_ge0 (ler0n R n) (mulr_ge0 (ler0n R 6) dn).
have eqn : r+b = (a+r) - (a-b) by ring.
rewrite eqn; apply: (le_trans (ler_normB _ _)).
apply: (le_trans (lerD h1 h2)).
rewrite addrACA.
apply: lerD.
- rewrite mulrDr addrC.
  apply: lerD; [apply: (ler_wpM2r un) | apply: (ler_wpM2r pn)].
  + by rewrite lerDr.
  by rewrite lerDl.
rewrite /aer_gaussian_transition_constant [leRHS]mulrDr addrC.
have kn' : 0 <= 4 * n%:R := mulr_ge0 (ler0n R 4) (ler0n R n).
rewrite [n%:R*4]mulrC.
apply: lerD; [apply: (ler_wpM2r vn) | apply: (ler_wpM2r qn)].
- by rewrite lerDr.
by rewrite lerDl ler0n.
Qed.
(** Source for [aer_gaussian_combined_factor]: blueprint
    eq:st:gamma and eq:lt:gaussian-curved. The height bound t
    may be restricted to the support of the tests. *)
Lemma aer_gaussian_combined_factor (B : R) :
  0 <= k -> 0 <= l -> 0 <= t -> 0 <= d -> 0 <= B -> d <= B * l ->
  H <= aer_gaussian_error_constant B * (l+t).
Proof.
move=> kn ln tn dn bn db.
have cn : 0 <= c by rewrite /aer_variation_constant le_max (mulr_ge0 (ler0n R 4) kn).
have hi : (if curved then geom t d l else 0) <= geom t d l.
  by case: curved; [exact: lexx | exact (aer_gaussian_geometric_positive m kn tn dn ln)].
apply: (le_trans (lerD (lexx beta) (lerD hi (lexx (6*d))))).
rewrite /aer_gaussian_geometric_factor /aer_gaussian_error_constant.
have lt' : l <= l+t by rewrite lerDl.
have tt : t <= l+t by rewrite lerDr.
have bh := le_trans db (ler_wpM2l bn lt').
have dim := addr_ge0 (mulr_ge0 (ler0n R 6) (ler0n R n)) (ler0n R 18).
have eqn : beta + (4*k * t + 12*d + 2*c * l + 6*d) =
    (6 * n%:R+18)*d + 4*k * t + 2*c * l by ring.
rewrite eqn [leRHS]mulrDl [(_ + _) * (l+t)]mulrDl -[(6 * n%:R+18)*B * (l+t)]mulrA.
exact (lerD (lerD (ler_wpM2l dim bh) (ler_wpM2l (mulr_ge0 (ler0n R 4) kn) tt))
  (ler_wpM2l (mulr_ge0 (ler0n R 2) cn) lt')).
Qed.

(** Source for [aer_gaussian_flat_factor]: blueprint lt:gaussian.
    The geometric coefficient vanishes, independently of t. *)
Lemma aer_gaussian_flat_factor : curved = false -> d = 0 -> H = 0.
Proof. by move=> -> ->; rewrite !mulr0 !addr0. Qed.
(** Source for [aer_gaussian_error_split]: blueprint lt:new-chart-tail.
    Separate the two contributions to an absolute error bound.
    The signed terms need not be unique. *)
Lemma aer_gaussian_error_split (e a b : R) :
  0 <= a -> 0 <= b -> `|e| <= a+b ->
  exists r t0 : R, [ /\ e = r+t0, `|r| <= a & `|t0| <= b ].
Proof.
move=> an bn; rewrite ler_norml=> /andP[lo hi].
case: (leP (-a) e)=> low.
- case: (leP e a)=> high.
  + by exists e,0; split; [rewrite addr0 | rewrite ler_norml low high | rewrite normr0].
  exists a,(e-a); split.
  + by rewrite addrC subrK.
  + by rewrite ger0_norm.
  by rewrite ler_norml; apply/andP; split; lra.
exists (-a),(e+a); split.
- by rewrite addrC addrK.
- by rewrite normrN ger0_norm.
by rewrite ler_norml; apply/andP; split; lra.
Qed.

(** Source for [aer_gaussian_balance]: blueprint eq:lt:gaussian-curved.
    The factor j accounts for physical volume, y is the signed
    Gaussian mass, and i and z are the tilt and radial integrals. *)
Theorem aer_gaussian_balance (y r i z u v j s : R) :
  0 <= k -> 0 <= l -> 0 <= t -> 0 <= d -> 0 <= j -> 0 <= u -> 0 <= v ->
  `|r+(i-z)| <= H*u + J*v ->
  exists e b : R,
    [ /\ s^+2*(2*(j*y)+j*r) = s^+2*(2*(j*y)-j*i) + s^+2*(j*z) + e + b,
      `|e| <= s^+2*H*(j*u), `|b| <= s^+2*J*(j*v) & H = 0 -> e = 0 ].
Proof.
move=> kn ln tn dn jn un vn hi.
have act : 0 <= (if curved then geom t d l else 0).
  by case: curved; [exact (aer_gaussian_geometric_positive m kn tn dn ln) | exact: lexx].
have an := addr_ge0 act (mulr_ge0 (ler0n R 6) dn).
have bn := mulr_ge0 (ler0n R n) (mulr_ge0 (ler0n R 6) dn).
have j0 : 0 <= J by rewrite /aer_gaussian_transition_constant addr_ge0 ?mulr_ge0 ?ler0n.
have [e [b [eqn le lb]]] := aer_gaussian_error_split
  (mulr_ge0 (addr_ge0 bn an) un) (mulr_ge0 j0 vn) hi.
have scale (a h w : R) : `|a| <= h*w -> `|s^+2*(j*a)| <= s^+2*h*(j*w).
  move=> high; rewrite normrM (ger0_norm (sqr_ge0 s)) (normrM j a) (ger0_norm jn).
  by rewrite -[leRHS]mulrA (mulrCA h); exact (ler_wpM2l (sqr_ge0 _) (ler_wpM2l jn high)).
exists (s^+2*(j*e)),(s^+2*(j*b)); split.
- have same : r = e+b-(i-z) by rewrite -eqn addrK.
  by rewrite same; ring.
- exact (scale _ _ _ le).
- exact (scale _ _ _ lb).
move=> zero; rewrite zero mul0r normr_le0 in le.
by rewrite (eqP le) !mulr0.
Qed.
End GaussianBalance.
