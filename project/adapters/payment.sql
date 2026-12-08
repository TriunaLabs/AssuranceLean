-- All parameters are bound by the driver; execution is one candidate transaction.
INSERT INTO events (tenant,subject,attempt,artifact,effect,payer,payee,units,body)
VALUES (:tenant,:subject,:attempt,:artifact,'charge',:payer,:payee,:units,'');
INSERT INTO events (tenant,subject,attempt,artifact,effect,payer,payee,units,body)
VALUES (:tenant,:subject,:attempt,:artifact,'audit',:payer,:payee,:units,'');
