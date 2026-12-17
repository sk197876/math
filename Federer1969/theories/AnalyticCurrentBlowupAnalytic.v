(** Federer (1969), 4.3.18, p. 458. The multiplication map
    and the graph change of coordinates are analytic on the
    prescribed domains. The reciprocal is taken at positive time. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws NormClassOneUP NormRegularity NormClassZeroPositiveLocus
  EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanScalarCoordinateAnalytic
  EuclideanScalarAssemblyAnalytic NormAnalyticUP NormAnalyticLocal NormAnalyticOperations
  NormAnalyticScalarProducts ScalarReciprocalAnalytic AnalyticCurrentBlowupMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AnalyticCurrentBlowupAnalytic.
Variable R : realType.
Variable n : nat.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation m := (1+n)%N.
Local Notation Full := (@setT (X m)).
Local Notation p := (@analytic_blowup_time R n).
Local Notation q := (@analytic_blowup_space R n).
Local Notation h := (@analytic_blowup_product R n).
Local Notation k := (@analytic_blowup_inverse_scaling R n).
Local Notation Z := [set w | 0 < p w].
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation Scalar A f := (@norm_analytic R (X m) R^o (N m) NS (hN m) hNS A f).
Local Notation Analytic d A f := (@norm_analytic R (X m) (X d) (N m) (N d) (hN m) (hN d) A f).

(** Source for [analytic_blowup_time_analytic]: p is the
    scalar coordinate in Federer 4.3.18, p. 458. *)
Lemma analytic_blowup_time_analytic : Scalar Full p.
Proof.
have hP := @euclidean_scalar_coordinate_analytic R m (lshift n (@ord0 0)).
apply: (@norm_analytic_domain_agreement R (X m) R^o (N m) NS (hN m) hNS Full _ _ _ hP).
by move=> x _; rewrite /analytic_blowup_time /euclidean_one_project /euclidean_block_split ffunE.
Qed.

Local Lemma analytic_blowup_space_coordinate i : Scalar Full (fun w => q w i).
Proof.
have hQ := @euclidean_scalar_coordinate_analytic R m (rshift 1 i).
apply: (@norm_analytic_domain_agreement R (X m) R^o (N m) NS (hN m) hNS Full _ _ _ hQ).
by move=> x _; rewrite /analytic_blowup_space /euclidean_block_split ffunE.
Qed.

(** Source for [analytic_blowup_product_analytic]: the original
    analytic map h(t,x)=tx of Federer 4.3.18, p. 458. *)
Lemma analytic_blowup_product_analytic : Analytic n Full h.
Proof.
have hP := analytic_blowup_time_analytic.
have hF i := @norm_analytic_scalar_product R (X m) (N m) (hN m) Full
  p (fun w => q w i) hP (analytic_blowup_space_coordinate i).
have hA := @euclidean_scalar_assembly_analytic R (X m) (N m) (hN m) Full n
  (fun i w => p w * q w i) (fun w _ => @norm_full_domain_interior R (X m) (N m) w) hF.
apply: (@norm_analytic_domain_agreement R (X m) (X n) (N m) (N n)
  (hN m) (hN n) Full _ _ _ hA).
by move=> w _; apply/ffunP=> i; rewrite /analytic_blowup_product !ffunE.
Qed.

(** Source for [analytic_blowup_positive_time_open]: the
    positive time domain Z in Federer 4.3.18, p. 458. *)
Lemma analytic_blowup_positive_time_open w : Z w -> norm_domain_interior (N m) Z w.
Proof.
have hP := norm_class_continuous (norm_analytic_class_all_orders analytic_blowup_time_analytic 0%N).
move=> hw.
have [r [hr hR]] := @norm_class_zero_positive_locus_interior R (X m) (N m) (hN m)
  Full p hP w Logic.I hw.
by exists r; split=> // v hv; exact: (hR v hv).2.
Qed.

(** Source for [analytic_blowup_inverse_scaling_analytic]: the
    analytic diffeomorphism k(t,x)=(t,t^{-1}x) on Z in Federer
    4.3.18, p. 458. Its inverse is (t,x) mapped to (t,tx). *)
Lemma analytic_blowup_inverse_scaling_analytic : Analytic m Z k.
Proof.
have hRestrict f : Scalar Full f -> Scalar Z f.
  exact: (@norm_analytic_open_restriction R (X m) R^o (N m) NS (hN m) hNS
    Full Z f (fun _ _ => Logic.I) analytic_blowup_positive_time_open).
have hP := hRestrict p analytic_blowup_time_analytic.
have hI : Scalar Z (fun w => (p w)^-1).
  apply: (@norm_analytic_compose_on R (X m) R^o R^o (N m) NS NS (hN m) hNS hNS
    Z [set z | z != 0] p (fun z => z^-1) _ hP (@scalar_reciprocal_analytic R)).
  by move=> w hw; exact: lt0r_neq0 hw.
have hF (i : 'I_m) : Scalar Z (fun w => k w i).
  rewrite -(splitK i); case: (split i)=> j.
  - apply: (@norm_analytic_domain_agreement R (X m) R^o (N m) NS (hN m) hNS Z p _ _ hP).
    by move=> w _; rewrite /analytic_blowup_inverse_scaling /analytic_blowup_pair
      euclidean_block_join_left /euclidean_one_embed ffunE.
  - have hQ := hRestrict _ (analytic_blowup_space_coordinate j).
    have hProd := @norm_analytic_scalar_product R (X m) (N m) (hN m) Z _ _ hI hQ.
    apply: (@norm_analytic_domain_agreement R (X m) R^o (N m) NS (hN m) hNS Z _ _ _ hProd).
    move=> w _; rewrite /analytic_blowup_inverse_scaling /analytic_blowup_pair
      euclidean_block_join_right.
    change ((p w)^-1 * (q w) j = [ffun i => (p w)^-1 * (q w) i] j).
    by rewrite ffunE.
have hA := @euclidean_scalar_assembly_analytic R (X m) (N m) (hN m) Z m
  (fun i w => k w i) analytic_blowup_positive_time_open hF.
apply: (@norm_analytic_domain_agreement R (X m) (X m) (N m) (N m)
  (hN m) (hN m) Z _ _ _ hA).
by move=> w _; apply/ffunP=> i; rewrite ffunE.
Qed.
End AnalyticCurrentBlowupAnalytic.
