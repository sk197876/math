(** Federer (1969), 4.3.11, p. 449: put each scalar weight
    in a compact chart before computing the projection slice.
    The two cutoffs equal one on the relevant compact sets,
    as in 4.1.1, pp. 344–345. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormOpenDomainLaws NormBoundedLinearTopology
  NormRegularity NormClassZeroComposition NormClassZeroTopology NormClassZeroScalarProduct
  NormCompactFunctionBound HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  FiniteCoordinates CompactSupportFunctionUP SmoothCompactSet SmoothCompactCutoffUP SmoothCompactCutoffExistence
  CurrentSpaces CurrentPointEvaluation CurrentSupportGeometry CurrentNeighbourhoodCutoff AlternatingForms AlternatingZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartWeights.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation U a := (fun _ : E a=>True).
Local Notation hU a := (fun (x:E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation NS := (fun t:R^o=>`|t|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation sp d := (@real_function_support R (XT d)).
Local Notation tv := (@current_test_value R h2 N (U N) (hU N) 0%N).
Local Notation st := (@current_test_support R h2 N 0%N (U N) (hU N)).
Variables (O : set (XT N)) (K : set (XT N)) (V : set (XT m)).
Variables (Phi : E N->E m) (Psi : E m->E N) (a : E N->R).
Hypotheses (hO:open O) (hOK:O `<=` K)
  (hV:open V) (hImage:@compact (XT m) (Phi @` K)) (hImageV:Phi @` K `<=` V)
  (hA:compact (sp N a)) (hAO:sp N a `<=` O)
  (ha:norm_class_zero (NX N) NS (U N) a)
  (hPsi:norm_class_zero (NX m) (NX N) (U m) Psi).

(** Source for [slice_transverse_chart_weights]: choose the
    ambient cutoff and the compact coordinate weight for a
    summand of the partition in Federer 4.3.11, p. 449. *)
Theorem slice_transverse_chart_weights :
  exists (gamma : @current_test_space R h2 N (U N) (hU N) 0%N)
         (W : set (XT N)) (beta : E m->R) (B : smooth_compact_set (hNX m) (U m)) (b : R),
    st gamma `<=` O /\ open W /\ sp N a `<=` W /\ W `<=` O /\
    (forall x,W x -> tv gamma x=@zero_form R (E N) R^o 1) /\
    norm_class_zero (NX m) NS (U m) (fun u=>a (Psi u)) /\
    norm_class_zero (NX m) NS (U m) beta /\ smooth_compact_carrier B `<=` V /\
    0<b /\ (forall u,`|beta u|<=b) /\
    (forall u,~smooth_compact_carrier B u -> beta u=0) /\
    (forall u,(Phi @` K) u -> beta u=a (Psi u)) /\
    forall u,beta u!=0 -> W (Psi u) /\ a (Psi u)!=0.
Proof.
pose KA := @Build_smooth_compact_set R (E N) (NX N) (hNX N) (U N)
  (sp N a) (subsetT _) hA.
have [gamma [hGamma [W [hW [hAW [hWO hOne]]]]]] :=
  @current_neighbourhood_scalar_cutoff R h2 N (U N) (hU N) KA O hO hAO (subsetT _).
have hVi u : V u -> norm_domain_interior (NX m) V u.
  move=> hu; exact: ((@norm_domain_interior_neighbourhood R (E m) (NX m) (hNX m) V u).2
    (open_nbhs_nbhs (conj hV hu))).
pose KV := @Build_smooth_compact_set R (E m) (NX m) (hNX m) V (Phi @` K) hImageV hImage.
have [tau hTau] := @smooth_compact_cutoff_exists R (E m) (NX m) (hNX m) m
  (@coordinate_basis R m) (@coordinate_basisP R m) V KV hVi.
have [Wtau [_ [hKTau hOneTau]]] := smooth_cutoff_neighbourhood_plateau hTau.
have hTauC : norm_class_zero (NX m) NS (U m) tau.
  apply/(@norm_class_zeroP R (E m) R^o (NX m) NS (hNX m) hNS).
  exact: (smooth_cutoff_class hTau 0%N).
have hComp : norm_class_zero (NX m) NS (U m) (fun u=>a (Psi u)).
  have e : (fun u : E m=>U m u /\ U N (Psi u))=U m.
    by apply/seteqP; split=> u; [|split].
  have h := @norm_class_zero_composition R (E m) (E N) R^o (NX m) (NX N) NS
    (U m) (U N) Psi a hPsi ha.
  by rewrite e in h.
pose beta u := tau u*a (Psi u).
have hBeta : norm_class_zero (NX m) NS (U m) beta.
  exact: (@norm_class_zero_scalar_product R (E m) R^o (NX m) NS hNS (U m) tau
    (fun u=>a (Psi u)) hTauC hComp).
pose B := @Build_smooth_compact_set R (E m) (NX m) (hNX m) (U m) (sp m tau)
  (subsetT _) (smooth_cutoff_compact hTau).
have [b [hb hB]] := @norm_class_zero_compact_bounded R (E m) R^o (NX m) NS (hNX m) hNS
  (U m) (sp m tau) beta (smooth_cutoff_compact hTau) (subsetT _) hBeta.
have hOff u : ~smooth_compact_carrier B u -> beta u=0.
  move=> hu; by rewrite /beta (real_function_zero_off_support hu) mul0r.
have hBound u : `|beta u|<=b.
  case: (pselect (smooth_compact_carrier B u))=> hu; first exact: (@hB u hu).
  by rewrite (@hOff u hu) normr0 ltW.
have hBetaOn u : (Phi @` K) u -> beta u=a (Psi u).
  move=> hu; by rewrite /beta (@hOneTau u (@hKTau u hu)) mul1r.
have hBetaW u : beta u!=0 -> W (Psi u) /\ a (Psi u)!=0.
  move=> hb0.
  have hA0 : a (Psi u)!=0.
    apply/eqP=> he; by move: hb0; rewrite /beta he mulr0 eqxx.
  split; last exact: hA0.
  apply: hAW.
  apply: contrapT=> hOffA.
  by move: hb0; rewrite /beta (real_function_zero_off_support hOffA) mulr0 eqxx.
exists gamma,W,beta,B,b.
by split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //;
  split; [exact: smooth_cutoff_support_in_domain hTau|split=> //].
Qed.
End ChartWeights.
