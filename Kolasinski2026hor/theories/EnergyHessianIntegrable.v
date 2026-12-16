(** MK2, Lemma 6.16, pp. 21–22.
    Integrate the slots of the Hessian along the segment as a
    symmetric form. Slot integrability suffices for this step. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanHomInnerCharts
  RealMetricBackground SymmetricForms EllipticTwoForm EllipticSystemForms EllipticIntegrationByParts
  TensorUP Bilinear LebesgueScalarMeasure MeasureUP MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralUniqueness RealSubsetIntegralGraph SummableRealFunctionUP
  SummableRealArithmetic TotalScalarCutoff.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IntegrableHessianAverage.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation B := (S_m H R^o 2).
Local Notation T := (real_line_metric R).
Local Notation I := ([set t : T | (t : R) \in `[0,1]]).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (@lebesgue_scalar_is_measure R).
Local Notation Int f a := (is_measure_subset_integral mu I (real_total_integrand f) a%:E).
Local Notation Cut := (@total_scalar_cutoff R T I).
Local Notation Tot f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma mk2_6_16_integrable_average_hessian_form (K : R -> B) :
  (forall s t : H, exists a : R, Int (fun r : T => elliptic_form_value (K r) s t) a) ->
  exists A : B, forall s : 2.-tuple H,
    Int (fun r : T => K r s) (A s).
Proof.
move=> hK.
pose F (s t : H) (r : T) := elliptic_form_value (K r) s t.
have [a ha] := choice (fun p : H*H => hK p.1 p.2).
pose A2 (s t : H) := a (s,t).
have hCut f b : Int f b <-> Tot (Cut f) b.
  exact: (@real_subset_integral_total R T mu I f (Cut f) b%:E
    (@total_scalar_cutoff_on R T I f) (@total_scalar_cutoff_off R T I f)).
have hA s t : Tot (Cut (F s t)) (A2 s t) := (hCut _ _).1 (ha (s,t)).
have hSym s t : A2 s t = A2 t s.
  have e : F s t = F t s.
    by apply: funext=> r; exact: (elliptic_form_symmetric_bilinear (K r)).2.
  have h := hA s t; rewrite e in h.
  exact: EFin_inj (measure_integral_unique h (hA t s)).
have hL t : linear (fun s => (A2 s t : R^o)).
  move=> b u v.
  have h := real_total_integral_add hm (real_total_integral_scale hm b (hA u t)) (hA v t).
  have e : Cut (F (b*:u+v) t) = fun r => b*Cut (F u t) r+Cut (F v t) r.
    apply: funext=> r; case: (pselect (I r))=> hr.
    - rewrite !total_scalar_cutoff_on // /F.
      by rewrite (bilDl (elliptic_form_symmetric_bilinear (K r)).1)
        (bilZl (elliptic_form_symmetric_bilinear (K r)).1).
    by rewrite !total_scalar_cutoff_off // mulr0 addr0.
  have hA' := hA (b*:u+v) t; rewrite e in hA'.
  exact: EFin_inj (measure_integral_unique hA' h).
have hR s : linear (fun t => (A2 s t : R^o)).
  move=> b u v; rewrite (hSym s (b*:u+v)) (hSym s u) (hSym s v).
  exact: hL.
have [A eA] := elliptic_two_form_exists (conj (conj hL hR) hSym).
exists A=> /tupleP [x t].
case/tupleP: t=> y t; rewrite (tuple0 t).
change (Int (F x y) (elliptic_form_value A x y)).
rewrite eA; exact: (hCut _ _).2 (hA x y).
Qed.
End IntegrableHessianAverage.
