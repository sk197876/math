(** OpenAI (2026), Lemma 2.7. Optimisation of the bound
    obtained from the first variation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section MultiplierScale.
Variable R : realType.

(** Source for [aer_multiplier_minimum]: blueprint lt:config,
    eq:lt:multiplier-oscillation. In the zero energy case the
    estimate holds with every positive t. *)
Lemma aer_multiplier_minimum (x a b d M : R) :
  0 <= b -> 0 <= d -> 0 <= M ->
  (forall t : R, 0 < t -> x <= a + b*(t^-1*d + t*M)) ->
  x <= a + b*(1+M)*Num.sqrt d.
Proof.
move=> bn dn mn bound.
case: (eqVneq d 0)=> [eq|nz].
- rewrite eq sqrtr0 mulr0 addr0.
  case: (leP x a)=> // ax.
  have bp : 0 < 1+b*M by apply: (lt_le_trans ltr01); rewrite lerDl (mulr_ge0 bn mn).
  pose t := (x-a)/(1+b*M).
  have tp : 0 < t by rewrite /t divr_gt0 // subr_gt0.
  have lt := bound t tp; rewrite eq mulr0 add0r in lt.
  have id : t*(1+b*M) = x-a by rewrite /t divfK // (gt_eqF bp).
  by nra.
have dp : 0 < d by rewrite lt_neqAle eq_sym nz dn.
have rp : 0 < Num.sqrt d by rewrite sqrtr_gt0.
have cmp := bound _ rp.
have one : (Num.sqrt d)^-1*d = Num.sqrt d.
  by rewrite -{2}(sqr_sqrtr dn) expr2 mulrA mulVf ?(gt_eqF rp) // mul1r.
by rewrite one in cmp; nra.
Qed.
(** Source for [aer_multiplier_scale]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The mass and the energy have
    the same volume scale. The contribution of the multiplier
    has one additional power of the radius. *)
Lemma aer_multiplier_scale (x a g f A D s L c b B d M H : R) :
  0 <= a -> 0 <= g -> 0 <= f -> 0 <= A -> 0 <= D -> 0 <= s -> 0 <= L ->
  0 <= d -> 0 <= M -> 0 <= H -> c*b <= d -> c*B <= M ->
  (forall t : R, 0 < t ->
    x <= (a*(g*(c*f)+c*A)*b + 2*(c*s*D)*L*(t^-1*b+t*B))*H) ->
  x <= (a*(g*f+A)+2*D*(1+M))*(d+s*L*Num.sqrt d)*H.
Proof.
move=> an gn fn ap dn sn ln dp mp hn energy mass bound.
pose P := a*(g*f+A).
pose Q := 2*D*(s*L).
have pn : 0 <= P := mulr_ge0 an (addr_ge0 (mulr_ge0 gn fn) ap).
have qn : 0 <= Q := mulr_ge0 (mulr_ge0 (ler0n R 2) dn) (mulr_ge0 sn ln).
have est t (tp : 0 < t) : x <= P*H*d + Q*H*(t^-1*d + t*M).
  apply: (le_trans (bound t tp)).
  have ip : 0 <= t^-1 by rewrite invr_ge0 (ltW tp).
  apply: (le_trans _ (lerD (ler_wpM2l (mulr_ge0 pn hn) energy)
    (ler_wpM2l (mulr_ge0 qn hn)
      (lerD (ler_wpM2l ip energy) (ler_wpM2l (ltW tp) mass))))).
  by rewrite /P /Q le_eqVlt; apply/orP; left; apply/eqP; ring.
apply: (le_trans (aer_multiplier_minimum (mulr_ge0 qn hn) dp mp est)).
have hi := mulr_ge0 (mulr_ge0 (ler0n R 2) dn) (addr_ge0 ler01 mp).
have rn := mulr_ge0 (mulr_ge0 sn ln) (sqrtr_ge0 d).
have d1 : d <= d+s*L*Num.sqrt d by rewrite lerDl.
have d2 : s*L*Num.sqrt d <= d+s*L*Num.sqrt d by rewrite lerDr.
have main := lerD (ler_wpM2l pn d1) (ler_wpM2l hi d2).
rewrite -mulrDl in main.
apply: (le_trans _ (ler_wpM2r hn main)).
by rewrite /P /Q le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End MultiplierScale.
