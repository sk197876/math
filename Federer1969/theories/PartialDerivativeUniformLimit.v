(** Federer (1969), 5.2.8, p. 544, with 5.2.2 and 3.1.24. If
    functions converge pointwise and their partial derivatives in one
    coordinate direction converge uniformly, then the limit has the
    limit of the partial derivatives as its partial derivative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals lra.
From Federer Require Import Hom RealNormUP GrassmannAbbreviations FiniteCoordinates
  InnerConvex NormDifferentialUP NormDifferentialScalar NormedCurveDerivativeUP
  NormPartialDerivative NormPartialDerivativeCalculus NormUniformDifferentialLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section PartialDerivativeUniformLimit.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Variable W : lmodType R.
Variable NW : W -> R.
Hypothesis hNW : is_real_norm NW.

(** Source for [partial_derivative_ray_linear]: Federer 5.2.8, p. 544,
    supporting the reduction of a partial derivative to the derivative
    of a curve. The map sending a real number s to s v is linear. *)
Lemma partial_derivative_ray_linear (v : W) : linear (fun s : R^o => s *: v).
Proof. by move=> c s u; rewrite scalerDl scalerA. Qed.

(** Source for [partial_derivative_ray_hom]: Federer 5.2.8, p. 544,
    supporting the reduction to curves. The linear map sends a real
    number s to s v. *)
Definition partial_derivative_ray_hom (v : W) : Hom R^o W :=
  @HomMap R R^o W (fun s => s *: v)
    (introT (asboolP _) (partial_derivative_ray_linear v)).

(** Source for [partial_derivative_ray_homE]: Federer 5.2.8, p. 544,
    supporting the reduction to curves. The value at s is s v. *)
Lemma partial_derivative_ray_homE (v : W) (s : R^o) :
  partial_derivative_ray_hom v s = s *: v.
Proof. by []. Qed.

(** Source for [partial_derivative_ray_hom_differential]: Federer
    5.2.8, p. 544, supporting the reduction to curves. A partial
    derivative v of f at x + t e_i gives the differential [s |-> s v]
    of the curve [t |-> f (x + t e_i)] at t. *)
Lemma partial_derivative_ray_hom_differential (f : X -> W) (x : X)
    (i : 'I_m) (t : R) (v : W) :
  has_norm_partial_derivative NW f (x + t *: (@coordinate_basis R m i)) i v ->
  has_norm_differential (fun s : R^o => `|s|) NW (fun _ => True)
    (fun s => f (x + s *: (@coordinate_basis R m i))) t
    (partial_derivative_ray_hom v).
Proof.
move=> hv.
apply: (proj2 (@norm_differential_real_source R W NW hNW (fun _ => True)
  (fun s => f (x + s *: (@coordinate_basis R m i))) t
  (partial_derivative_ray_hom v))).
split.
- by exists 1; split; first exact: ltr01.
- rewrite partial_derivative_ray_homE scale1r.
  exact: (@norm_partial_coordinate_curve R m W NW f x i t v hv).
Qed.

(** Source for [partial_derivative_uniform_limit]: Federer 5.2.8,
    p. 544, the uniform convergence of D_i g_eps to D_i g (see 5.2.2).
    If g_k converges pointwise to g and the partial derivatives q_k of
    g_k in direction i converge uniformly to q, then q x is the partial
    derivative of g in direction i at x. *)
Theorem partial_derivative_uniform_limit (gk qk : nat -> X -> W)
    (g q : X -> W) (i : 'I_m) :
  (forall k x, has_norm_partial_derivative NW (gk k) x i (qk k x)) ->
  (forall x tolerance, 0 < tolerance -> exists k0 : nat,
    forall k, (k0 <= k)%N -> NW (gk k x - g x) < tolerance) ->
  (forall tolerance, 0 < tolerance -> exists k0 : nat,
    forall k, (k0 <= k)%N -> forall x, NW (qk k x - q x) < tolerance) ->
  forall x, has_norm_partial_derivative NW g x i (q x).
Proof.
move=> hDer hPoint hUnif x.
pose e := @coordinate_basis R m i.
pose F (k : nat) (s : R^o) := gk k (x + s *: e).
pose f (s : R^o) := g (x + s *: e).
pose D (k : nat) (s : R^o) := partial_derivative_ray_hom (qk k (x + s *: e)).
pose L (s : R^o) := partial_derivative_ray_hom (q (x + s *: e)).
have hConvex : is_inner_convex (fun _ : R^o => True) by [].
have hDiff : forall k s, True -> has_norm_differential (fun s : R^o => `|s|) NW
    (fun _ => True) (F k) s (D k s).
  move=> k s _; exact: (partial_derivative_ray_hom_differential (hDer k _)).
have hBounded : forall s, True -> norm_bounded_linear (fun s : R^o => `|s|) NW (L s).
  move=> s _; exists (NW (q (x + s *: e))); split.
    exact: (real_seminorm_nonnegative hNW.1).
  move=> h; rewrite /L partial_derivative_ray_homE (real_seminorm_scale hNW.1).
  by rewrite mulrC.
have hConv : forall s, True -> forall tolerance : R, 0 < tolerance ->
    exists k0 : nat, forall k, (k0 <= k)%N -> NW (F k s - f s) < tolerance.
  move=> s _ tolerance hTol; exact: (hPoint (x + s *: e) tolerance hTol).
have hUnifD : forall tolerance : R, 0 < tolerance -> exists k0 : nat,
    forall k, (k0 <= k)%N -> forall s, True -> forall v : R^o,
    NW ((D k s - L s) v) <= tolerance * `|v|.
  move=> tolerance hTol; have [k0 hk0] := hUnif tolerance hTol.
  exists k0=> k hk s _ v.
  have hEval : (D k s - L s) v = v *: (qk k (x + s *: e) - q (x + s *: e)).
    rewrite hom_addE /D /L !partial_derivative_ray_homE scalerBr.
    by congr (_ + _).
  rewrite hEval (real_seminorm_scale hNW.1) mulrC.
  apply: ler_wpM2r; first exact: normr_ge0.
  exact: ltW (hk0 k hk (x + s *: e)).
have hLim := @norm_uniform_differential_limit R R^o W (fun s : R^o => `|s|) NW
  (@scalar_absolute_value_norm R) hNW (fun _ => True) F D f L
  hConvex hDiff hBounded hConv hUnifD 0 I.
have [_ hCurve] := proj1 (@norm_differential_real_source R W NW hNW
  (fun _ => True) f 0 (L 0)) hLim.
move=> tolerance hTol; have [d [hd hb]] := hCurve tolerance hTol.
exists d; split=> // t ht.
have hh := hb t ht.
rewrite /f /L partial_derivative_ray_homE scale1r add0r scale0r addr0 in hh.
exact: hh.
Qed.

(** Source for [partial_derivative_parametric_uniform_limit]: Federer
    5.2.8, p. 544, the uniform convergence of D_i g_eps to D_i g as eps
    approaches 0 (see 5.2.2). For 0 < e <= d let g_e have partial
    derivative q_e in direction i. If g_e converges pointwise to g and
    q_e converges uniformly to q as e approaches 0, then q x is the
    partial derivative of g in direction i at x. *)
Theorem partial_derivative_parametric_uniform_limit (d : R)
    (ge qe : R -> X -> W) (g q : X -> W) (i : 'I_m) :
  0 < d ->
  (forall e, 0 < e <= d -> forall x,
    has_norm_partial_derivative NW (ge e) x i (qe e x)) ->
  (forall x tolerance, 0 < tolerance -> exists delta, 0 < delta /\
    forall e, 0 < e <= delta -> NW (ge e x - g x) < tolerance) ->
  (forall tolerance, 0 < tolerance -> exists delta, 0 < delta /\
    forall e, 0 < e <= delta -> forall x, NW (qe e x - q x) < tolerance) ->
  forall x, has_norm_partial_derivative NW g x i (q x).
Proof.
move=> hd hDer hPoint hUnif.
pose eps (k : nat) := d / (k.+1)%:R.
have hEpsPos : forall k, 0 < eps k.
  by move=> k; rewrite /eps divr_gt0 // ltr0n.
have hEpsLe : forall k, eps k <= d.
  move=> k; rewrite /eps ler_pdivrMr ?ltr0n //.
  by rewrite ler_peMr ?(ltW hd) // ler1n.
have hEpsMono : forall k l, (k <= l)%N -> eps l <= eps k.
  move=> k l hkl; rewrite /eps ler_pdivrMr ?ltr0n // mulrAC.
  rewrite ler_pdivlMr ?ltr0n // ler_pM2l // ler_nat ltnS.
  exact: hkl.
have hEpsSmall : forall delta, 0 < delta -> exists k0 : nat,
    forall k, (k0 <= k)%N -> 0 < eps k <= delta.
  move=> delta hDelta.
  have hq : 0 <= d / delta by rewrite divr_ge0 // ltW.
  exists (Num.bound (d / delta))=> k hk.
  rewrite hEpsPos /=.
  apply: le_trans (hEpsMono _ _ hk) _.
  rewrite /eps ler_pdivrMr ?ltr0n // mulrC -ler_pdivrMr //.
  apply: le_trans (ltW (archi_boundP hq)) _.
  by rewrite ler_nat.
have hDerK : forall k x, has_norm_partial_derivative NW (ge (eps k)) x i
    (qe (eps k) x).
  move=> k x; apply: hDer; by rewrite hEpsPos hEpsLe.
apply: (@partial_derivative_uniform_limit (fun k => ge (eps k))
  (fun k => qe (eps k)) g q i hDerK).
- move=> x tolerance hTol; have [delta [hDelta hb]] := hPoint x tolerance hTol.
  have [k0 hk0] := hEpsSmall delta hDelta.
  exists k0=> k hk; exact: (hb (eps k) (hk0 k hk)).
- move=> tolerance hTol; have [delta [hDelta hb]] := hUnif tolerance hTol.
  have [k0 hk0] := hEpsSmall delta hDelta.
  exists k0=> k hk x; exact: (hb (eps k) (hk0 k hk) x).
Qed.

End PartialDerivativeUniformLimit.
