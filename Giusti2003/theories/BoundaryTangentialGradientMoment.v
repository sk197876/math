(** Giusti (2003), Theorem 10.3, p. 353, (10.11).
    Sum the squared norms of the actual weak gradient entries to
    recover the integral of the squared length of the tangential
    derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import ModuleQuotient SubspaceCarrier MeasureUP MeasureIntegralUP
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpNormLaws TotalScalarLpFiniteSeminorm
  EllipticFiniteTestIntegrals.
From Giusti2003 Require Import SquareIntegrablePairing.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryScalarLpMoment.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable f : X -> R.
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation N := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation F := (GRing.Lmodule.clone R (X -> R^o) _).
Local Notation V := (@giusti_ltwo_subspace R X mu hm).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma giusti_10_3_scalar_lp_quadratic_moment :
  L f -> Int (fun x => (f x)^+2) ((N f)^+2) /\ 0 <= N f.
Proof.
move=> hf.
split; last first.
  have h := @total_scalar_lp_norm_nonnegative R X mu hm (2:R)%:E f hf.1 hf.2.1.
  by rewrite -(@finite_total_scalar_lp_norm_exact R X mu hm _ _ hf) lee_fin in h.
pose g : subspace_space V := @subspace_lift R F V f hf.
have hg : @subspace_val R F V g = f := @subspace_liftE R F V f hf.
have hI := (@giusti_ltwo_pairing_integral R X mu hm g g).1.
rewrite (@giusti_ltwo_pairing_square R X mu hm g) hg in hI.
have e : (fun x => (f x)^+2) = fun x => f x*f x.
  by apply: funext=> x; rewrite expr2.
by rewrite e.
Qed.
End BoundaryScalarLpMoment.

Section GradientMoment.
Variables (R : realType) (X : choiceType) (I : finType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable f : I -> X -> R.
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation N := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation F := (GRing.Lmodule.clone R (X -> R^o) _).
Local Notation V := (@giusti_ltwo_subspace R X mu hm).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_10_3_finite_quadratic_moment (K : R) :
  0 <= K -> (forall i, L (f i) /\ N (f i) <= K) ->
  exists a,
    Int (fun x => \sum_(i : I) (f i x)^+2) a /\
    a <= #|I|%:R*K^+2.
Proof.
move=> hK hF.
have hSquare i : Int (fun x => (f i x)^+2) ((N (f i))^+2).
  exact: (@giusti_10_3_scalar_lp_quadratic_moment R X mu hm (f i) (hF i).1).1.
exists (\sum_(i : I) (N (f i))^+2); split.
  exact: (@elliptic_finite_test_integrals_sum R X mu hm I
    (fun i x => (f i x)^+2) _ hSquare).
have e : (\sum_(i : I) K^+2) = #|I|%:R*K^+2.
  by rewrite sumr_const cardT mulr_natl.
rewrite -e.
apply: ler_sum=> i _.
have hn : 0 <= N (f i).
  have h := @total_scalar_lp_norm_nonnegative R X mu hm (2:R)%:E (f i)
    (hF i).1.1 (hF i).1.2.1.
  by rewrite -(@finite_total_scalar_lp_norm_exact R X mu hm _ _ (hF i).1) lee_fin in h.
by rewrite (ler_sqr hn hK); exact: (hF i).2.
Qed.
End GradientMoment.
