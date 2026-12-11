(** Giusti (2003), section 10.4, pp. 369–370, equations (10.61)
    and (10.62). Finite families of scalar quadratic errors give the
    squared Euclidean and Hilbert–Schmidt errors of the smooth tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import MeasureUP MeasureIntegralUP SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP SubspaceCarrier
  EllipticFiniteTestIntegrals ExtendedRealOrderLimit RealErrorOrderLimit FiniteRealCombinationLimit.
From Giusti2003 Require Import SquareIntegrablePairing.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletCoordinateSquareConvergence.
Variables (R : realType) (X : choiceType) (I : finType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation F := (GRing.Lmodule.clone R (X -> R^o) _).
Local Notation V := (@giusti_ltwo_subspace R X mu hm).
Local Notation N := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_10_62_coordinate_square_convergence (d : nat -> I -> X -> R^o) :
  (forall j i, L (d j i)) -> (forall i, Lim (fun j => N (d j i))) ->
  exists a : nat -> R, (forall j, Int (fun x => \sum_(i : I) (d j i x)^+2) (a j)) /\ Lim a.
Proof.
move=> hL hLim.
pose b i j := (N (d j i))^+2.
have hb i j : Int (fun x => (d j i x)^+2) (b i j).
  pose f := @subspace_lift R F V (d j i) (hL j i).
  have h := (@giusti_ltwo_pairing_integral R X mu hm f f).1.
  rewrite giusti_ltwo_pairing_square in h.
  change (Int (fun x => d j i x*d j i x) (b i j)) in h.
  have e : (fun x => (d j i x)^+2) = fun x => d j i x*d j i x.
    by apply: funext=> x; rewrite expr2.
  by rewrite e.
have hbl i : Lim (b i).
  apply: real_error_extended_order_limit=> epsilon he.
  have he' : 0 < Num.sqrt epsilon by rewrite sqrtr_gt0.
  have [J hJ] := @extended_finite_order_limit_error R (fun j => N (d j i)) 0 _ (hLim i) he'.
  exists J=> j hj.
  have h := hJ j hj.
  have hN := @function_seminorm_nonnegative R X L N
    (@finite_total_scalar_lp_norm_laws R X mu hm (2:R)%:E) _ (hL j i).
  rewrite subr0 (ger0_norm hN) -(ltr_sqr hN (ltW he')) (sqr_sqrtr (ltW he)) in h.
  by rewrite /b subr0 (ger0_norm (sqr_ge0 _)).
exists (fun j => \sum_(i : I) b i j); split.
- move=> j; exact: (@elliptic_finite_test_integrals_sum R X mu hm I _ _ (fun i => hb i j)).
have h := @finite_real_combination_order_limit R I (enum I) b (fun _ => 0) (fun _ => 1)
  (fun i _ => hbl i).
have eL : (fun j : nat => (\sum_(i <- enum I) 1 * b i j)%:E) =
    fun j => (\sum_(i : I) b i j)%:E.
  apply: funext=> j; congr (_%:E).
  rewrite big_enum; by apply: eq_bigr=> i _; rewrite mul1r.
have e0 : (\sum_(i <- enum I) (1:R)*0) = 0.
  by apply: big1=> i _; rewrite mulr0.
by rewrite eL e0 in h.
Qed.
End DirichletCoordinateSquareConvergence.
