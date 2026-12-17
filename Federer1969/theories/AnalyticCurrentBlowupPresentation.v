(** Federer (1969), 4.3.18, p. 458. Pull the block equations
    back by h(t,x)=tx. The differential is surjective at every
    nonzero time, so the defining covectors remain independent. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals topology.
From Federer Require Import Hom TraceCyclic FiniteIndependence FiniteBasisCriterion
  RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormRegularity NormOpenDomainLaws
  NormBoundedLinearTopology NormClassZeroTopology NormDifferentialChain NormDifferentialLocal
  NormAnalyticUP NormAnalyticLocal NormAnalyticOperations NormAnalyticScalarProducts
  AnalyticChainOrientationField AnalyticChainBlockCutGeometry
  AnalyticCurrentBlowupMaps AnalyticCurrentBlowupDifferential AnalyticCurrentBlowupAnalytic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticCurrentBlowupPresentation.
Variable R : realType.
Variables n m : nat.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation T d := (real_norm_metric_space (hN d)).
Local Notation o := (1+n)%N.
Local Notation d := (m.+1).
Local Notation p := (@analytic_blowup_time R n).
Local Notation h := (@analytic_blowup_product R n).
Local Notation Dh := (@analytic_blowup_differential R n).
Local Notation ns := (fun z : R^o => `|z|).
Local Notation hns := (@scalar_absolute_value_norm R).
Local Notation Full := (@setT (X o)).
Local Notation Scalar k U f := (@norm_analytic R (X k) R^o (N k) ns (hN k) hns U f).

(** Source for [analytic_blowup_codimension]: the equations
    have the same number in both spaces in Federer 4.3.18, p. 458. *)
Lemma analytic_blowup_codimension : (o-d = n-m)%N.
Proof. by rewrite !add1n subSS. Qed.

(** Source for [analytic_blowup_product_continuous]: continuity of
    h(t,x)=tx in the preimage construction of Federer 4.3.18, p. 458,
    by the continuity of the analytic map (3.1.24, pp. 237–239). *)
Lemma analytic_blowup_product_continuous : continuous (fun w : T o => (h w : T n)).
Proof.
move=> w.
exact: (@norm_class_zero_continuous_at R (X o) (X n) (N o) (N n)
  (hN o) (hN n) Full h w
  (norm_class_continuous (norm_analytic_class_all_orders (@analytic_blowup_product_analytic R n) 0%N))
  Logic.I).
Qed.

Variables U S : set (X n).
Variables (f : 'I_(n-m) -> X n -> R) (g : X n -> R).
Local Notation V := (h @^-1` U).
Local Notation P := (fun i => (cast_ord analytic_blowup_codimension i)).
Local Notation F := (fun i w => f (P i) (h w)).
Local Notation G := (fun w => g (h w)).
Hypothesis hP : @is_functional_analytic_presentation R n m U S f g.

Local Lemma analytic_blowup_preimage_open : @open (T o) V.
Proof.
exact: ((@continuousP (T o) (T n) _).1 analytic_blowup_product_continuous U hP.2.1).
Qed.

Local Lemma analytic_blowup_preimage_interior x : V x -> norm_domain_interior (N o) V x.
Proof.
move=> hx; apply: (@norm_domain_interior_neighbourhood R (X o) (N o) (hN o) V x).2.
exact: (open_nbhs_nbhs (conj analytic_blowup_preimage_open hx)).
Qed.

Local Lemma analytic_blowup_scalar_compose k : Scalar n U k -> Scalar o V (fun w => k (h w)).
Proof.
move=> hk.
apply: (@norm_analytic_compose_on R (X o) (X n) R^o (N o) (N n) ns
  (hN o) (hN n) hns V U h k (fun _ hw => hw) _ hk).
exact: (@norm_analytic_open_restriction R (X o) (X n) (N o) (N n)
  (hN o) (hN n) Full V h (subsetT V) analytic_blowup_preimage_interior
  (@analytic_blowup_product_analytic R n)).
Qed.

(** Source for [analytic_blowup_block_presentation]: the pulled-back
    equations F_i=f_i∘h of Federer 4.3.18, p. 458. Include p in
    the nonvanishing cutoff to express the positive-time component
    inside the regular preimage. This also handles a centre in S. *)
Theorem analytic_blowup_block_presentation :
  @is_functional_analytic_presentation R o d V
    [set w | S (h w) /\ p w <> 0] F (fun w => G w * p w).
Proof.
have hPA : Scalar o V p := @norm_analytic_open_restriction R (X o) R^o (N o) ns
  (hN o) hns Full V p (subsetT V) analytic_blowup_preimage_interior
  (@analytic_blowup_time_analytic R n).
have [hmn [hU [hf [hg [hEq hDiff]]]]] := hP.
split; first by rewrite !add1n.
split; first exact: analytic_blowup_preimage_open.
split; first by move=> i; exact: analytic_blowup_scalar_compose (hf (P i)).
split; first exact: (norm_analytic_scalar_product (analytic_blowup_scalar_compose hg) hPA).
pose P' := cast_ord (esym analytic_blowup_codimension).
have hPP : cancel P P' by move=> i; apply: val_inj.
have hP'P : cancel P' P by move=> i; apply: val_inj.
split.
- move=> w; split.
  + move=> [hS hNonzero]; have [hw [he hg0]] := (hEq (h w)).1 hS.
    split; first exact: hw.
    split; first by move=> i; exact: he (P i).
    move/eqP; rewrite mulf_eq0=> /orP [/eqP e|/eqP e]; [exact: hg0 e|exact: hNonzero e].
  + move=> [hw [he hgp]]; split.
    * apply/(hEq (h w)); split; first exact: hw.
      split; first by move=> i; rewrite -(hP'P i); exact: he (P' i).
      by move=> e; apply: hgp; rewrite /G e mul0r.
    * by move=> e; apply: hgp; rewrite e mulr0.
- move=> w [hS hp0].
  have [D [hD hInd]] := hDiff (h w) hS.
  pose comp (a : Hom (X n) R^o) := hom_comp a (Dh w).
  have hComp : linear comp := (@hom_comp_bilinear R (X o) (X n) R^o).1 (Dh w).
  pose K := @HomMap R (Hom (X n) R^o) (Hom (X o) R^o) comp (introT (asboolP _) hComp).
  exists (fun i => hom_comp (D (P i)) (Dh w)); split.
  + move=> i.
    have hChain := @norm_differential_chain R (X o) (X n) R^o (N o) (N n) ns
      (hN o) (hN n) hns Full U h (f (P i)) w (Dh w) (D (P i))
      (@analytic_blowup_has_differential R n w) (hD (P i)).
    have hw := ((hEq (h w)).1 hS).1.
    exact: (@norm_differential_restrict R (X o) R^o (N o) ns
      (fun x => Full x /\ U (h x)) V _ _ _
      (fun x hx => conj Logic.I hx) (@analytic_blowup_preimage_interior w hw) hChain).
  + change (finite_independent (fun i => hom_as_linear K (D (P i)))).
    apply: finite_independent_map (finite_independent_reindex hPP hP'P hInd).
    move=> a b he; apply: hom_ext=> x.
    have hp1 : p w != 0 by apply/eqP.
    have [v <-] := @analytic_blowup_differential_surjective R n w hp1 x.
    exact: (congr1 (fun L : Hom (X o) R^o => L v) he).
Qed.

(** Source for [analytic_blowup_block_differentials]: the actual
    defining covectors in the exterior orientation computation of
    Federer 4.3.18, pp. 458–459. The derivative of each F_i is
    Df_i(tx) composed with D[(t,x) ↦ tx]. *)
Lemma analytic_blowup_block_differentials
    (D : X n -> 'I_(n-m) -> Hom (X n) R^o)
    (hD : forall x, U x -> forall i, has_norm_differential (N n) ns U (f i) x (D x i)) :
  forall w, V w -> forall i,
    has_norm_differential (N o) ns V (F i) w (hom_comp (D (h w) (P i)) (Dh w)).
Proof.
move=> w hw i.
have hChain := @norm_differential_chain R (X o) (X n) R^o (N o) (N n) ns
  (hN o) (hN n) hns Full U h (f (P i)) w (Dh w) (D (h w) (P i))
  (@analytic_blowup_has_differential R n w) (@hD (h w) hw (P i)).
exact: (@norm_differential_restrict R (X o) R^o (N o) ns
  (fun x => Full x /\ U (h x)) V _ _ _
  (fun x hx => conj Logic.I hx) (@analytic_blowup_preimage_interior w hw) hChain).
Qed.
End AnalyticCurrentBlowupPresentation.
