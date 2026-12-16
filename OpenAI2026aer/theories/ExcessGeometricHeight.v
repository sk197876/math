(** OpenAI (2026), Section 5.3.
    Terms involving the height gradient in the two tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import ExcessGeometric NormalErrorFactor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessGeometricHeight.
Variable R : realType.
Variables s g a e b t : R.
Local Notation U := (aer_excess_geometric_budget s g a e b t).
Hypotheses (sn : 0 <= s) (s1 : s <= 1) (gn : 0 <= g)
  (an : 0 <= a) (a1 : a <= s^+2) (en : 0 <= e) (gb : g <= b) (tn : 0 <= t).
Variables u v B : R.
Hypotheses (un : 0 <= u) (vn : 0 <= v) (v2 : v <= 2)
  (sq : v^+2 <= 4*a) (bn : 0 <= B) (hi : g*(1+u^+2) <= b).
Local Notation young := (@aer_excess_tilt_weight R s g a e b t gn an en gb tn).
Local Notation bounds := (@aer_excess_budget_order R s g a e b t gn an en gb tn).

(** Source for [aer_excess_horizontal_gradient]: blueprint
    eq:lt:horizontal-height-error. The two coefficients include
    the differential of the normal frame and the shear. *)
Theorem aer_excess_horizontal_gradient (x y c d h : R) :
    0 <= x -> x^+2 <= e -> 0 <= y -> y^+2 <= e ->
    c <= B -> d <= B ->
    `|h| <= v*((c*x+d*y)*(s*u*g)) -> `|h| <= 4*B*U.
Proof.
move=> xn xe yn ye cb db le.
apply: (le_trans le).
have size := lerD (ler_wpM2r xn cb) (ler_wpM2r yn db).
have cost := ler_wpM2l vn (ler_wpM2r (mulr_ge0 (mulr_ge0 sn un) gn) size).
apply: (le_trans cost).
have first := young vn sq xn xe un hi.
have last := young vn sq yn ye un hi.
apply: (le_trans _ (le_trans (ler_wpM2l bn (lerD first last)) _)).
- by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_excess_vertical_trace]: blueprint eq:lt:normal-error.
    The second derivative enters here with a uniform bound only.
    No well separation is required. *)
Theorem aer_excess_vertical_trace (l D r j h K c : R) :
    0 <= l -> 0 <= K -> K* l <= B -> D <= 12 ->
    0 <= r -> r^+2 <= e -> 0 <= h -> h^+2 <= e -> 0 <= j -> j <= e ->
    `|c| <= K*aer_normal_test_error l v D r j h ->
    s^+2*(g* `|c|) <= 24*B*U.
Proof.
move=> ln kn kl d1 rn re hn he jn je le.
have [_ l1 _ l2 _] := bounds.
have jp := sqrtr_ge0 j.
have xe : Num.sqrt j^+2 <= e by rewrite sqr_sqrtr.
have dr := ler_wpM2r (mulr_ge0 rn jp) d1.
have pr := sqr_ge0 (r-Num.sqrt j).
have pv := sqr_ge0 (v/2-r).
have ph := sqr_ge0 (v/2-h).
have px := sqr_ge0 (v/2-Num.sqrt j).
have vj := ler_wpM2r jn v2.
have tr : D*r*Num.sqrt j+v*(h+r+j+Num.sqrt j) <= 3*a+17*e.
  rewrite mulrA in dr; move: sq; nra.
have step : `|c| <= B*(3*a+17*e).
  apply: (le_trans le).
  rewrite /aer_normal_test_error.
  have last := ler_wpM2r (addr_ge0 (mulr_ge0 (ler0n R 3) an)
    (mulr_ge0 (ler0n R 17) en)) kl.
  apply: (le_trans _ (le_trans (ler_wpM2l (mulr_ge0 kn ln) tr) last)).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
apply: (le_trans (ler_wpM2l (sqr_ge0 s) (ler_wpM2l gn step))).
have eqn : s^+2*(g*(B*(3*a+17*e))) =
    B*(3*(s^+2*(g*a))+17*(s^+2*(g*e))) by ring.
rewrite eqn -[24*B*U]mulrA [24*(_*_)]mulrCA.
apply: (ler_wpM2l bn).
have sq1 := exprn_ile1 2 sn s1.
have sa := le_trans (ler_piMl (mulr_ge0 gn an) sq1) l1.
have se := le_trans (ler_wpM2l (sqr_ge0 s) (ler_wpM2r en gb)) l2.
have [un0 _ _ _ _] := bounds.
lra.
Qed.

(** Source for [aer_excess_vertical_gradient]: blueprint eq:lt:normal-error.
    Multiplication by the square of the radius removes the
    inverse radius in the spatial derivative. *)
Theorem aer_excess_vertical_gradient (x d h c : R) :
    0 < s -> 0 <= x -> x^+2 <= e -> 0 <= d <= B -> 0 <= h ->
    h <= t+g/s*u -> `|c| <= d*v*x*h ->
    s^+2* `|c| <= 4*B*U.
Proof.
move=> sp xn xe /andP[dn db] hn size err.
have step := le_trans err (ler_pM (mulr_ge0 (mulr_ge0 dn vn) xn) hn
  (ler_wpM2r xn (ler_wpM2r vn db)) size).
have eqn : s^+2*(B*v*x*(t+g/s*u)) = B*(s^+2*((v*x)*t)+v*x*(s*u*g)).
  by field; rewrite gt_eqF.
apply: (le_trans (ler_wpM2l (sqr_ge0 s) step)).
rewrite eqn -[4*B*U]mulrA [4*(_*_)]mulrCA; apply: (ler_wpM2l bn).
have le := young vn sq xn xe un hi.
have [_ _ l2 _ l4] := bounds.
have out := le_trans (ler_wpM2l (sqr_ge0 s)
  (ler_wpM2r en (ltac:(by rewrite lerDr (le_trans gn gb)) : t <= b+t))) l2.
have vx : v*x <= 1+e by have := sqr_ge0 (x-1); move: (ler_wpM2r xn v2); nra.
have term := ler_wpM2l (sqr_ge0 s) (ler_wpM2r tn vx).
by rewrite mulrDl mul1r mulrDr [e*t]mulrC in term; lra.
Qed.
End ExcessGeometricHeight.
