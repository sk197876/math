(** Giusti (2003), section 10.3, the regular-boundary argument.
    Count the gradient and Hessian terms in a physical Hessian
    entry together so that the estimate uses their full moments. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal ring lra.
From Federer Require Import MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic TotalScalarLpUP.
From Giusti2003 Require Import BoundaryFiniteMixingMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianMixingMoment.
Variables (R : realType) (E : choiceType) (m k : nat).
Local Notation J1 := [the finType of ('I_m * 'I_m * 'I_k)%type].
Local Notation J2 := [the finType of ('I_m * 'I_k)%type].
Local Notation J := [the finType of (J1 + J2)%type].
Variables (a : 'I_m -> 'I_m -> E -> R) (ad : 'I_m -> 'I_m -> 'I_m -> E -> R).
Variables (W : 'I_m -> 'I_m -> 'I_k -> E -> R) (F : 'I_m -> 'I_k -> E -> R).
Variables (W0 : 'I_m -> 'I_m -> 'I_k -> R) (F0 : 'I_m -> 'I_k -> R).
Variable pole : E.
Variable mu : set E -> \bar R.
Hypothesis hmu : is_measure mu.
Variable U : set E.
Local Notation nu := (measure_restrict mu U).
Local Notation hm := (measure_restrict_is_measure hmu U).
Local Notation I g a := (is_measure_integral nu (real_total_integrand g) a%:E).
Local Notation LP := (total_scalar_lp nu (2:R)%:E).
Local Notation Hess i l j x := (\sum_q (a l q x*(\sum_d W d q j x*a i d x)+ad i l q x*F q j x)).
Local Notation SquareW f x := (\sum_(d < m) \sum_(q < m) \sum_(v < k) (f d q v x)^+2).
Local Notation SquareF f x := (\sum_(q < m) \sum_(v < k) (f q v x)^+2).
Local Notation CenterW := (fun d q v x => W d q v x-W0 d q v).
Local Notation CenterF := (fun q v x => F q v x-F0 q v).

Theorem giusti_10_13_physical_hessian_mixing_moment i l j B C eps delta bW bF dW dF mass :
  0 <= B -> 0 <= C -> 0 <= eps -> 0 <= delta -> 0 <= mass -> nu setT=mass%:E ->
  (forall h q, `|a h q pole| <= B) -> (forall h q x, U x -> `|a h q x| <= B) ->
  (forall h q x, U x -> `|a h q x-a h q pole| <= eps) ->
  (forall q, `|ad i l q pole| <= C) ->
  (forall q x, U x -> `|ad i l q x-ad i l q pole| <= delta) ->
  LP (fun x => Hess i l j x) ->
  I (fun x => SquareW CenterW x) bW -> I (fun x => SquareF CenterF x) bF ->
  I (fun x => SquareW W x) dW -> I (fun x => SquareF F x) dF ->
  let L0 := \sum_q (a l q pole*(\sum_d W0 d q j*a i d pole)+ad i l q pole*F0 q j) in
  exists b, I (fun x => (Hess i l j x-L0)^+2) b /\
    0 <= b <= 2*#|J|%:R*((B^+2+C)^+2*(bW+bF)+(2*B*eps+delta)^+2*(dW+dF)).
Proof.
move=> hB hC hE hD hMass hMassE hPole hBound hVar hDPole hDVar hLP hCW hCF hW hF L0.
pose c (z : J) x := if z is inl q then (if q.2==j then a l q.1.2 x*a i q.1.1 x else 0)
  else if z is inr q then (if q.2==j then ad i l q.1 x else 0) else 0.
pose f (z : J) x := if z is inl q then W q.1.1 q.1.2 q.2 x
  else if z is inr q then F q.1 q.2 x else 0.
pose c0 z := c z pole.
pose f0 (z : J) := if z is inl q then W0 q.1.1 q.1.2 q.2
  else if z is inr q then F0 q.1 q.2 else 0.
have pair3 (g : 'I_m -> 'I_m -> 'I_k -> R) :
    (\sum_(q : J1) g q.1.1 q.1.2 q.2) = \sum_d \sum_q \sum_v g d q v.
  by rewrite (pair_bigA _ (fun d q => \sum_v g d q v)) (pair_bigA _ (fun dq v => g dq.1 dq.2 v)).
have pair2 (g : 'I_m -> 'I_k -> R) :
    (\sum_(q : J2) g q.1 q.2) = \sum_q \sum_v g q v.
  by rewrite (pair_bigA _ g).
have hSum (w : 'I_m -> 'I_m -> 'I_k -> R) (f1 : 'I_m -> 'I_k -> R) x :
    (\sum_(z : J) c z x*(if z is inl q then w q.1.1 q.1.2 q.2
                          else if z is inr q then f1 q.1 q.2 else 0)) =
    \sum_q (a l q x*(\sum_d w d q j*a i d x)+ad i l q x*f1 q j).
  rewrite big_sumType /c /=.
  rewrite (pair3 (fun d q v => (if v==j then a l q x*a i d x else 0)*w d q v)).
  rewrite (pair2 (fun q v => (if v==j then ad i l q x else 0)*f1 q v)).
  have e1 : (\sum_d \sum_q \sum_(v < k)
    (if v==j then a l q x*a i d x else 0)*w d q v) =
    \sum_q a l q x*(\sum_d w d q j*a i d x).
    rewrite exchange_big.
    apply: eq_bigr=> q _; rewrite mulr_sumr.
    apply: eq_bigr=> d _.
    rewrite (bigD1 j) //= eqxx big1 ?addr0; last by move=> v /negbTE ->; rewrite mul0r.
    by ring.
  have e2 : (\sum_q \sum_(v < k) (if v==j then ad i l q x else 0)*f1 q v) =
    \sum_q ad i l q x*f1 q j.
    apply: eq_bigr=> q _.
    rewrite (bigD1 j) //= eqxx big1 ?addr0; last by move=> v /negbTE ->; rewrite mul0r.
    by [].
  by rewrite e1 e2 -big_split.
have eVal x : \sum_z c z x*f z x = Hess i l j x := @hSum (fun d q v => W d q v x) (fun q v => F q v x) x.
have eMean : \sum_z c0 z*f0 z=L0 := @hSum W0 F0 pole.
have h0 : 0 <= B^+2+C := addr_ge0 (sqr_ge0 _) hC.
have h1 : 0 <= 2*B*eps+delta := addr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 2) hB) hE) hD.
have hC0 z : `|c0 z| <= B^+2+C.
  case: z=> [[[d q] v]|[q v]]; rewrite /c0 /c /=; case: (v==j); rewrite ?normr0 //.
  - rewrite normrM; apply: le_trans (ler_pM (normr_ge0 _) (normr_ge0 _) (hPole l q) (hPole i d)) _.
    by rewrite expr2 lerDl.
  apply: le_trans (hDPole q) _.
  have := sqr_ge0 B.
  lra.
have hC1 z x (hx : U x) : `|c z x-c0 z| <= 2*B*eps+delta.
  case: z=> [[[d q] v]|[q v]]; rewrite /c0 /c /=; case: (v==j); rewrite ?subrr ?normr0 //.
  - have hEq : a l q x*a i d x-a l q pole*a i d pole =
        a l q x*(a i d x-a i d pole)+(a l q x-a l q pole)*a i d pole by ring.
    rewrite hEq; apply: le_trans (ler_normD _ _) _.
    rewrite !normrM.
    have hL := ler_pM (normr_ge0 _) (normr_ge0 _) (hBound l q x hx) (hVar i d x hx).
    have hR := ler_pM (normr_ge0 _) (normr_ge0 _) (hVar l q x hx) (hPole i d).
    apply: le_trans (lerD hL hR) _.
    have e0 : B*eps+eps*B = 2*B*eps by ring.
    by rewrite e0 lerDl.
  apply: le_trans (hDVar q x hx) _.
  by rewrite lerDr mulr_ge0 ?ler0n ?mulr_ge0.
have hf : I (fun x => \sum_z (f z x)^+2) (dW+dF).
  have h := @real_total_integral_add R E nu hm _ _ _ _ hW hF.
  apply: (measure_integral_graph_equivalent _ h)=> x q.
  by rewrite !real_total_integrand_graph big_sumType /f /=
    (pair3 (fun d l j => (W d l j x)^+2)) (pair2 (fun l j => (F l j x)^+2)).
have hf0 : I (fun x => \sum_z (f z x-f0 z)^+2) (bW+bF).
  have h := @real_total_integral_add R E nu hm _ _ _ _ hCW hCF.
  apply: (measure_integral_graph_equivalent _ h)=> x q.
  by rewrite !real_total_integrand_graph big_sumType /f /f0 /=
    (pair3 (fun d l j => (W d l j x-W0 d l j)^+2)) (pair2 (fun l j => (F l j x-F0 l j)^+2)).
have hLP0 := @giusti_10_13_scalar_quadratic_shift R E nu hm mass L0 _ hMass hMassE hLP.
have eLP : (fun x => (\sum_z c z x*f z x)-(\sum_z c0 z*f0 z)) = (fun x => Hess i l j x-L0).
  by apply: funext=> x; rewrite eVal eMean.
have hLP1 : LP (fun x => (\sum_z c z x*f z x)-(\sum_z c0 z*f0 z)) by rewrite eLP.
have [b [hb hQ]] := @giusti_10_13_finite_chart_mixing_moment R E J mu hmu U c f c0 f0
  (B^+2+C) (2*B*eps+delta) (bW+bF) (dW+dF) h0 h1 hC0 hC1 hLP1 hf0 hf.
exists b; split; last exact hQ.
by apply: (measure_integral_graph_equivalent _ hb)=> x q; rewrite !real_total_integrand_graph eVal eMean.
Qed.
End BoundaryHessianMixingMoment.
