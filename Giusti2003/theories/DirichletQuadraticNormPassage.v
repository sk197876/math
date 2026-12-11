(** Giusti (2003), section 10.2, (10.33)–(10.35).
    The quadratic norms of the compact Dirichlet tests converge
    to the quadratic norm of the represented field. This passes
    the Poincaré bound to the comparison solution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import InnerProductUP InnerMetric InnerNorm HilbertFormCompactness RadialHolderExtensionPolar
  RealNormUP NormMetric VectorDaniellHypotheses MeasureUP MeasureIntegralUP
  MeasurableFunctionUP MeasurableNormedFunctionUP MeasurableTotalNormedArithmetic
  SeparableTargetNormedMeasurability
  PartialFunctionBasic EllipticL2 MeasureLpNormTotal SummableRealFunctionUP
  ExtendedRealOrderLimit RealErrorOrderLimit RealFiniteOrderLimitSum.
From Giusti2003 Require Import InteriorHarmonicGradientDecay.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletQuadraticNormPassage.
Variables (R : realType) (E : choiceType) (Y : lmodType R).
Variable dot : Y -> Y -> R.
Hypothesis hY : is_inner_product dot.
Local Notation N := (inner_norm hY).
Local Notation GN := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hY).
Local Notation NT := (real_norm_metric_space GN).
Hypothesis hSep : is_separable_normed_space GN.
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation iso f := (partial_function_total (f : E -> T)).
Local Notation normed f := (partial_function_total (f : E -> NT)).
Local Notation M f := (is_measure_measurable_function mu (iso f)).
Local Notation MS f a := (M f /\ I (fun x => (N (f x))^+2) a).
Local Notation L f := (elliptic_l2_norm mu (iso f)).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Lemma giusti_10_35_total_hilbert_norm_change (f g : E -> Y) a b d :
  MS f a -> MS g b -> MS (fun x => f x-g x) d ->
  `|Num.sqrt a-Num.sqrt b| <= Num.sqrt d.
Proof.
move=> [hf ha] [hg hb] [he hd].
pose e x := f x-g x.
have [D [hD hDense]] := hSep.
have hMeas w (hw : M w) : is_measurable_normed_function mu (normed w) :=
  @separable_target_measurable_normed R E Y N GN D mu hm (normed w) hD hDense
    (@elliptic_inner_norm_measurable R E mu Y dot hY (iso w) hm hw).
have [ha0 ea] := @giusti_10_28_ltwo_norm_of_square_moment R E Y dot hY mu hm f a hf ha.
have [hb0 eb] := @giusti_10_28_ltwo_norm_of_square_moment R E Y dot hY mu hm g b hg hb.
have [hd0 ed] := @giusti_10_28_ltwo_norm_of_square_moment R E Y dot hY mu hm e d he hd.
have hp : (1:R) <= 2 by rewrite ler1n.
have hF := @total_lp_norm_triangle R E Y N GN mu hm 2 hp e g (hMeas e he) (hMeas g hg).
have eF : (fun x => e x+g x)=f by apply: funext=> x; rewrite /e subrK.
rewrite /elliptic_l2_norm in ea eb ed.
rewrite eF ea ed eb -EFinD lee_fin in hF.
have hNeg := @measurable_normed_total_scale R E Y N GN mu hm (-1) e (hMeas e he).
have en := @total_lp_norm_scale R E Y N GN mu hm 2 hp (-1) e (hMeas e he).
rewrite normrN normr1 mul1e ed in en.
have hG := @total_lp_norm_triangle R E Y N GN mu hm 2 hp (fun x => (-1)*:e x) f hNeg (hMeas f hf).
have eG : (fun x => (-1)*:e x+f x)=g by apply: funext=> x; rewrite /e scaleN1r opprB subrK.
rewrite eG eb en ea -EFinD lee_fin in hG.
rewrite ler_norml; apply/andP; split; lra.
Qed.

Theorem giusti_10_35_total_hilbert_quadratic_limit (f : E -> Y) a (f_j : nat -> E -> Y) (a_j d : nat -> R) :
  MS f a -> (forall j, MS (f_j j) (a_j j)) -> (forall j, MS (fun x => f_j j x-f x) (d j)) ->
  Lim d -> extended_order_limit (fun j => (Num.sqrt (a_j j))%:E) (Num.sqrt a)%:E.
Proof.
move=> hf hF hErr hLim.
apply: (@real_integral_error_comparison_limit R _ (fun j => Num.sqrt (d j)) _).
- move=> j; exact: (@giusti_10_35_total_hilbert_norm_change (f_j j) f (a_j j) a (d j) (hF j) hf (hErr j)).
apply: real_error_extended_order_limit=> epsilon he.
have [J hJ] := @extended_finite_order_limit_error R d 0 (epsilon^+2) hLim (exprn_gt0 _ he).
exists J=> j hj.
have hd : 0 <= d j.
  have h := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 _) (hErr j).2.
  by rewrite lee_fin in h.
have h := hJ j hj.
rewrite subr0 (ger0_norm hd) in h.
rewrite subr0 (ger0_norm (sqrtr_ge0 _)) -(ltr_sqr (sqrtr_ge0 _) (ltW he)) sqr_sqrtr //.
Qed.
End DirichletQuadraticNormPassage.
