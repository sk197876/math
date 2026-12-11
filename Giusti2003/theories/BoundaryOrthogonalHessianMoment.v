(** Giusti (2003), section 8.5 and (10.63). Rotate a constant
    Hessian together with the field, and transport the centred
    moment by orthogonal change of variables. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanOrthogonalAdjointInverse
  OrthogonalMaps FiniteCoordinates EuclideanCoordinateMetric SphereIntegralParametric
  InnerNorm InnerMetric Bilinear HilbertFormCompactness RealNormUP NormMetric Hom
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  TotalScalarLpUP SummableRealFunctionUP SummableRealArithmetic FiniteSumCauchy EllipticFiniteTestIntegrals.
From Giusti2003 Require Import BoundaryRestrictedSquareMajorant BoundaryOrthogonalPatchIntegral.
From Giusti2003 Require Import BoundaryFiniteMixingMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryOrthogonalHessianMoment.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation e := (@coordinate_basis R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation J0 := [the finType of ('I_m * 'I_m)%type].
Local Notation J := [the finType of ('I_m * 'I_m * 'I_k)%type].
Variable Q : Hom X X.
Hypothesis hQ : is_orthogonal_map dot dot (hom_as_linear Q).
Local Notation q := (hom_as_linear Q : E -> E).
Variable P : set E.
Local Notation U := (q @` P).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I gamma F a := (is_measure_integral gamma (real_total_integrand F) a%:E).
Local Notation LP gamma := (total_scalar_lp gamma (2:R)%:E).
Variables (W : 'I_m -> 'I_m -> 'I_k -> X -> R) (L0 : 'I_m -> 'I_m -> 'I_k -> R).
Local Notation Rw i l j x := (\sum_o Q (e l) o*(\sum_d W d o j (Q x)*Q (e i) d)).
Local Notation Rt i l j := (\sum_o Q (e l) o*(\sum_d L0 d o j*Q (e i) d)).
Local Notation S w c x := (\sum_(i < m) \sum_(l < m) \sum_(j < k) (w i l j x-c i l j)^+2).
Variable mass : R.
Hypotheses (hMass : 0 <= mass) (hMassE : mu P setT=mass%:E).

Theorem giusti_10_63_orthogonal_hessian_centred_moment b :
  (forall i l j, LP (mu P) (fun x => Rw i l j x)) -> I (mu U) (fun x => S W L0 x) b ->
  exists a, I (mu P) (fun x => S (fun i l j x => Rw i l j x) (fun i l j => Rt i l j) x) a /\
    a <= #|J|%:R*#|J0|%:R*b.
Proof.
move=> hW hb.
have hI := (@giusti_10_3_orthogonal_patch_integral R m (hom_as_linear Q) hQ P
  (fun x => S W L0 x) b%:E).2 hb.
have hCap := @real_total_integral_scale R E (mu P) (hm P) _ _ #|J0|%:R hI.
have hQnorm i : NX (Q (e i)) = 1.
  have h := @orthogonal_map_norm R X X dot dot hX hX (hom_as_linear Q) hQ (e i).
  by change (NX (Q (e i))=NX (e i)) in h; rewrite h coordinate_basis_inner_norm.
have hOne i l : `|Q (e i) l| <= 1.
  have h := @euclidean_coordinate_norm_bound R m l (Q (e i)).
  by rewrite hQnorm in h.
have hLocal i l j : exists a, I (mu P) (fun x => (Rw i l j x-Rt i l j)^+2) a /\ a <= #|J0|%:R*b.
  have hLp := @giusti_10_13_scalar_quadratic_shift R E (mu P) (hm P) mass (Rt i l j)
    (fun x => Rw i l j x) hMass hMassE (hW i l j).
  have hDom x : (Rw i l j x-Rt i l j)^+2 <= #|J0|%:R*S W L0 (Q x).
    pose f (v : J0) := (W v.2 v.1 j (Q x)-L0 v.2 v.1 j)*(Q (e i) v.2*Q (e l) v.1).
    have e0 : Rw i l j x-Rt i l j = \sum_(v : J0) f v.
      rewrite -(pair_bigA _ (fun o d => f (o,d))) -sumrN -big_split /=.
      apply: eq_bigr=> o _.
      rewrite -mulrBr -sumrN -big_split /= mulr_sumr.
      by apply: eq_bigr=> d _; rewrite /f; ring.
    rewrite e0.
    have hN := @finite_sum_cauchy_squared R J0 predT f.
    rewrite cardT in hN.
    rewrite cardE.
    apply: le_trans hN (@ler_wpM2l R _ (ler0n R _) _ _ _).
    have e1 : (\sum_(v : J0) (f v)^+2) = \sum_o \sum_d (f (o,d))^+2.
      by rewrite (pair_bigA _ (fun o d => (f (o,d))^+2)).
    rewrite e1 exchange_big.
    apply: ler_sum=> d _; apply: ler_sum=> o _.
    rewrite /f exprMn.
    have h0 := ler_pM (normr_ge0 _) (normr_ge0 _) (hOne i d) (hOne l o).
    rewrite mul1r -normrM in h0.
    have h1 : (Q (e i) d*Q (e l) o)^+2 <= 1.
      have h := lerXn2r 2 (normr_ge0 _) (ler01 : (0:R) <= 1) h0.
      by move: h; rewrite -normrX (ger0_norm (sqr_ge0 _)) expr1n.
    apply: le_trans (@ler_wpM2l R _ (sqr_ge0 _) _ _ h1) _.
    rewrite mulr1 (bigD1 j) //= lerDl.
    by apply: sumr_ge0=> j0 _; exact: sqr_ge0.
  have [a [ha /andP[_ hA]]] := @giusti_10_3_square_moment_from_majorant R E Leb hLeb P _ _ _ hLp hCap
    (fun x _ => hDom x).
  by exists a.
have hEach (v : J) := hLocal v.1.1 v.1.2 v.2.
have [a ha] := choice hEach.
exists (\sum_v a v); split.
- have h := @elliptic_finite_test_integrals_sum R E (mu P) (hm P) J
    (fun v x => (Rw v.1.1 v.1.2 v.2 x-Rt v.1.1 v.1.2 v.2)^+2) a (fun v => (ha v).1).
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  rewrite !real_total_integrand_graph.
  rewrite (pair_bigA _ (fun i l => \sum_(j < k) (Rw i l j x-Rt i l j)^+2)).
  by rewrite (pair_bigA _ (fun il j => (Rw il.1 il.2 j x-Rt il.1 il.2 j)^+2)).
apply: le_trans (_ : \sum_v a v <= \sum_(v : J) #|J0|%:R*b) _.
- by apply: ler_sum=> v _; exact: (ha v).2.
have eCount : #|[pred _ : J | true]| = #|J| by apply: eq_card=> x.
rewrite sumr_const eCount -[(_ *+ _)]mulr_natr.
have e : (#|J0|%:R*b)*#|J|%:R = #|J|%:R*#|J0|%:R*b by ring.
by rewrite e.
Qed.
End BoundaryOrthogonalHessianMoment.
