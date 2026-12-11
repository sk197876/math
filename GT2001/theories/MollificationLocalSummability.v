(** Gilbarg and Trudinger (2001), §7.2, pp. 147–149.
    A finite-exponent Lebesgue-space field is locally integrable
    in the sense required to form its actual smooth convolution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric
  EuclideanLebesgueDimensions EuclideanCompactLebesgueData
  SmoothCompactSet LocallyIntegrableVectorFieldUP
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableNormedCharacteristic MeasurableFunctionUP MeasureCharacteristicIntegral
  PartialFunctionUP CharacteristicFunctionUP CharacteristicFunctionSealed
  TotalScalarLpUP LinfinitySequenceEnvelope TotalLpPairingBound ConjugateExponents LpConjugatePair RealPower
  SummableRealFunctionUP.
From GT2001 Require Import PotentialLpHolder SobolevLonePassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MollificationLocalSummability.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Variable p : R.
Local Notation q := (finite_conjugate_exponent p).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Lemma gt_7_2_finite_lp_locally_integrable (f : X -> R) :
  1 < p -> total_scalar_lp Leb p%:E f ->
  @is_locally_integrable_vector_field R X R^o NX NS GX GS Leb f.
Proof.
move=> hp hf; constructor; first exact hf.2.1.
move=> K.
pose C := (smooth_compact_carrier K : set T).
pose chi := @CharacteristicFunction.value R T C.
have hChi := @CharacteristicFunction.laws R T C.
have hC := @euclidean_smooth_compact_lebesgue_measurable R n setT K.
have hFin : Leb C \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative hm C.
  exact: (@euclidean_smooth_compact_lebesgue_finite R n setT K).
pose m := fine (Leb C).
have hm0 : 0 <= m := fine_ge0 (measure_nonnegative hm C).
have hChiM : is_measure_measurable_function Leb (total_scalar_function chi).
  exact: (@measurable_normed_characteristic R T Leb hm C chi hChi hC).1.
have hI : Int chi m.
  rewrite /m fineK //.
  exact: (@measure_characteristic_integral R T Leb hm C chi hChi hC).
have hq : 1 < q := finite_conjugate_exponent_strict hp.
have ePow : (fun x => real_power `|chi x| q) = chi.
  apply: funext=> x; rewrite /chi; case: (pselect (C x))=> hx.
  - by rewrite (characteristic_on_set hChi hx) normr1 real_power_one_base.
  have hNZ : q != 0 by rewrite gt_eqF //; exact: lt_trans ltr01 hq.
  by rewrite (characteristic_off_set hChi hx) normr0 (real_power_zero_base hNZ).
have [hW _] := @gt_scalar_lp_of_power R T Leb hm q chi m (ltW hq) hm0 hChiM
  (eq_ind_r (fun g => Int g m) hI ePow).
have hFA := @total_scalar_lp_absolute R T Leb hm p%:E f hf.
have hPair : is_lp_conjugate_pair p%:E q%:E by left; exists p.
have [b [hb _]] := @total_lp_pairing_integral_bound R T Leb hm p%:E q%:E
  (fun x => `|f x|) chi hPair hFA hW.
have eProd : (fun x => `|f x|*chi x) =
    (fun x : T => if pselect (smooth_compact_carrier K x) then `|f x| else 0).
  apply: funext=> x; rewrite /chi; case: pselect=> hx.
  - by rewrite (characteristic_on_set hChi hx) mulr1.
  by rewrite (characteristic_off_set hChi hx) mulr0.
rewrite eProd in hb; by exists b.
Qed.
End MollificationLocalSummability.
