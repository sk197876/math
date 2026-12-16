(** MK2, Lemma 7.4. The Taylor polynomial in Menne's cutoff
    has the displayed constant, zero linear term and quadratic
    Hilbert term. The Hessian at zero has operator norm at most one. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm HilbertFormCompactness InnerNormInequalities
  RealNormUP NormClassOneUP NormRegularity NormSmoothFields ContinuousMultilinearUP
  ContinuousMultilinearSealed ContinuousMultilinearZero NormHigherDifferentialUP
  NormHigherDifferentialUnique NormJetUP NormTaylorRemainderBound PolynomialFunctions.
From MK2 Require Import AreaIntegrand AreaIntegrandSmooth AreaIntegrandLineExpansion AreaIntegrandOrigin.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Quadratic.
Variable R : realType.
Variables m n : nat.
Local Notation H := (Hom (R_n R m.+1) (R_n R n)).
Local Notation Phi := (@mk2_7_2_area_integrand R m.+1 n).
Local Notation B := (@euclidean_hom_inner_product R m.+1 n).
Local Notation hB := (@euclidean_hom_inner_productP R m.+1 n).
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).

(** Source for [area_taylor_second_polynomial]: proof of MK2 Lemma 7.4,
    the second Taylor polynomial is 1 + |L|²/2. *)
Lemma area_taylor_second_polynomial (P : PolynomialFunction H R^o) :
  is_norm_jet_polynomial N ev ZN setT Phi 2%N 0 P ->
  forall L, P L = 1 + (N L)^+2 / 2.
Proof.
move=> hP L.
have hClass := @mk2_7_2_area_integrand_smooth R m.+1 n.
have [D hD] := @norm_smooth_fields_exist R H R^o N NS hN hNS setT Phi hClass.
have hActual j x := (hD j).1 x I.
have [h1 h2] := @area_integrand_origin_directional_fields R m n D hActual (hD 2%N).2 L.
have [E [hE hEval]] := norm_jet_polynomial_expansion hP.
have he j (hj : (j<=2)%N) : E j = D j 0 :=
  norm_higher_differential_unique hN hNS hZ (hE j hj) (hActual j 0).
have h0 : ev 0%N [ffun _ : 'I_0 => L] (D 0%N 0) = 1.
  rewrite (zero_arity_arguments_unique [ffun _ : 'I_0 => L] [ffun _ : 'I_0 => (0:H)]).
  by rewrite (hActual 0%N 0).2 area_integrand_origin.
rewrite hEval subr0 /norm_taylor_value !big_ord_recl big_ord0 /=.
rewrite !he // h0 h1 h2 inner_norm_sqr !invr1 !scale1r ?scaler0 !addr0 ?add0r.
change (1+(2:R)^-1 * B L L = 1 + B L L / 2).
by rewrite [(_^-1 * _)]mulrC.
Qed.

(** Source for [area_hessian_origin_norm_bound]: MK2 Lemma 7.4.
    The norm bound follows from the Hilbert pairing in Remark 7.3. *)
Lemma area_hessian_origin_norm_bound (A : Z 2%N) :
  has_norm_higher_differential N ev ZN setT Phi 2%N 0 A -> ZN 2%N A <= 1.
Proof.
move=> hA.
have [_ [_ [B0 [hB0 hSlots]]]] := @mk2_7_3_area_origin_differentials R m n.
have hEq := norm_higher_differential_unique hN hNS hZ hA hB0.
rewrite hEq.
apply: (multilinear_operator_least (continuous_multilinear_norm_laws (hZ 2%N) B0)).
  exact: ler01.
move=> u.
have hu : u = [ffun i : 'I_2 => if i == ord0 then u ord0 else u ord_max].
  apply/ffunP=> i; case: (area_hessian_slot_cases i)=> ->; by rewrite ffunE.
rewrite {1}hu hSlots big_ord_recl big_ord1 /= mul1r.
have he : lift ord0 ord0 = (ord_max : 'I_2) by apply: val_inj.
rewrite he.
exact: (inner_cauchy hB _ _).
Qed.
End Quadratic.
