(** OpenAI (2026), Proposition 5.4. The comparison between two mergers. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessSupport
  ContactPotential GaussianDifferentiation ExcessBarrier ExcessBarrierControl
  ExcessBarrierDrift ExcessBarrierMargin ExcessBarrierOrder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessBarrierComparison.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables (multi : bool) (b : R).
Local Notation p := (@aer_excess_offset R multi).
Local Notation q := (@aer_excess_offset_rate R multi).
Local Notation B := (@aer_excess_inverse_coefficient R b).
Local Notation F := (@aer_excess_barrier R multi b).
Variables (P : nat) (C K l r : R) (I A Z U dA f D Y R0 G : line -> line).
Local Notation a := (fun t => 2*t-L (I t)).
Local Notation val0 := (fun t : line => (F (a t) (I t) (Z t) (U t) : line)).
Local Notation cost := (fun t => ((a t)^+P)^-1*I t).
Local Notation w := (fun t => (B (a t))^-1).
Local Notation path := (fun t => l <= t <= r).
Local Notation prior t :=
  (forall v, l <= v <= t -> U v <= (B (a v)+1)*I v).
Hypotheses (lr : l <= r) (p4 : (4 <= P)%N) (large : 10 <= K) (cn : 0 <= C)
  (big : 32*(C+1) <= b) (low : forall t, path t -> 32*(C+1) <= a t)
  (ip : forall t, path t -> 0 < I t)
  (zs : forall t, path t -> 0 <= Z t <= I t)
  (ci : forall t, path t -> {for t, continuous I})
  (ca : forall t, path t -> {for t, continuous (a : line -> line)})
  (cu : forall t, path t -> {for t, continuous U})
  (dz : forall t, path t -> diff Z t (f t))
  (rate : forall t, path t -> `|f t| <= C*I t)
  (yn : forall t, path t -> 0 <= Y t)
  (source : forall t, path t -> f t+D t <= 2*I t)
  (tangent : forall t, path t -> aer_excess_tangent l r K t I A (dA t))
  (slope : forall t, path t -> I t = A t ->
    f t+Y t+R0 t <= dA t /\ 2*I t-cost t <= D t+Y t+f t)
  (moment : forall t, l <= t < r -> prior t ->
    exists dU H, [ /\ 0 <= H <= D t, diff U t dU,
      dU <= 2*D t+(10*H+cost t),
      4*w t*D t <= R0 t+4*(w t)^+2*U t+2*w t*(10*H+cost t) &
      (multi = false -> H = 0) /\
      (multi -> 0 <= G t /\ 40 <= a t/64*G t /\ f t+G t*H <= cost t) ]).

Local Lemma excess_comparison_level t : path t -> 1 <= a t.
Proof.
move=> it; have := @low t it; rewrite mulrDr mulr1.
by have := mulr_ge0 (ler0n R 32) cn; lra.
Qed.

(** Source for [aer_excess_barrier_continuous]: blueprint
    eq:ex:comparison. Continuity suffices at both endpoints. *)
Theorem aer_excess_barrier_continuous t :
    path t -> {for t, continuous val0}.
Proof.
move=> it.
have ap := lt_le_trans ltr01 (excess_comparison_level it).
have cp := real_derivative_continuous_at
  (@aer_excess_offset_derivative R multi (a t) ap).
have cb := real_derivative_continuous_at
  (@aer_excess_inverse_coefficient_derivative R b (a t) ap).
have at0 := @ca t it.
have cz := real_derivative_continuous_at (@dz t it).
rewrite /aer_excess_barrier.
apply: cvgB; last first.
  apply: cvgM; last exact cz.
  exact (@continuous_comp line line line a p t at0 cp).
apply: cvgB; last exact (@cu t it).
apply: cvgM; first exact (@continuous_comp line line line a B t at0 cb).
exact (cvgB (@ci t it) cz).
Qed.

(** Source for [aer_excess_barrier_comparison]: blueprint
    eq:ex:comparison and eq:ex:barrier-derivative.
    The lower tangent is chosen once at a possible last
    equality. The geometric estimates are only needed while
    the earlier moment is below its enlarged bound. *)
Theorem aer_excess_barrier_comparison :
    0 <= val0 l -> 0 <= val0 r.
Proof.
move=> initial.
apply: (@aer_excess_barrier_margin R l r val0 I lr
  (fun t ht => @aer_excess_barrier_continuous t ht) ci ip initial).
move=> t it zero active.
have pt := introT andP (conj (andP it).1 (ltW (andP it).2)).
have prev : prior t.
  move=> v hv.
  have pv := introT andP (conj (andP hv).1 (le_trans (andP hv).2 (andP pt).2)).
  have [first _ _ _ _] := @aer_excess_barrier_coefficient R b (a v) C cn
    (excess_comparison_level pv) big.
  have [_ _ offset _] := @aer_excess_barrier_offset R multi (a v) C cn (@low v pv).
  exact (@aer_excess_barrier_minorant R multi b (a v) (I v) (Z v) (U v)
    (andP (@zs v pv)).1 first offset (active _ hv)).
destruct (@moment t it prev) as [dU [H [hd du high radial [single several]]]].
destruct (@tangent t pt) as [g [dI [radius [rp same dg side minor]]]].
have slope0 : (f t+Y t+R0 t <= dI /\ 2*I t-cost t <= D t+Y t+f t) \/
    dI = K*I t.
  by case: side=> [[reset ->]|[_ ->]]; [left; exact (@slope t pt reset)|right].
pose y := ((a t)^+2)^-1.
pose h := (((y+q (a t))*Z t-y*I t)/I t).
pose v := (B (a t)+h)*dI-2*h*I t-dU-(B (a t)+p (a t))*f t.
have positive : 0 < v := @aer_excess_barrier_drift R multi b P (a t) C K
  (G t) (I t) (Z t) (D t) H (Y t) (U t) (R0 t) dI (f t) dU p4 large cn big
  (@low t pt) (@ip t pt) (@zs t pt) (@yn t pt) hd zero (@rate t pt)
  (@source t pt) high radial slope0 single several.
pose G0 := fun u => F (2*u-L (g u)) (g u) (Z u) (U u).
have gpos : 0 < g t by rewrite same; exact (@ip t pt).
have level : 0 < 2*t-L (g t).
  by rewrite same; exact (lt_le_trans ltr01 (excess_comparison_level pt)).
have eqn : h*g t = (((2*t-L (g t))^+2)^-1+q (2*t-L (g t)))*Z t-
    ((2*t-L (g t))^+2)^-1*g t.
  by rewrite same /h divfK ?(gt_eqF (@ip t pt)).
have der := @aer_excess_barrier_derivative R multi b g Z U t dI (f t) dU h
  gpos level dg (@dz t pt) du eqn.
exists G0,v,radius; split=> //.
- by rewrite same in der.
- by rewrite /G0 same.
move=> u /andP[tu ur] close.
have pu := introT andP (conj (le_trans (andP it).1 (ltW tu)) ur).
have short : `|u-t| < radius by rewrite (gtr0_norm (ltac:(by rewrite subr_gt0) : 0 < u-t)).
have a1 := excess_comparison_level pu.
have [first _ _ _ _] := @aer_excess_barrier_coefficient R b (a u) C cn a1 big.
apply: (@aer_excess_barrier_order R multi b u (I u) (Z u) (U u) (g u)
  (minor _ pu short) (andP (@zs u pu)).1 a1).
exact (le_trans (ltac:(by rewrite ler1n) : (1:R) <= 16) first).
Qed.
End ExcessBarrierComparison.
